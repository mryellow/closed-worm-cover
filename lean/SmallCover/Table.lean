module

public import SmallCover.Check
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
What `leafOk` says, in whole numbers and with no packing: some order of the vectors of the leaf goes once round by angle, with its partial sums within `R` of a point.
-/

namespace SmallCover

set_option maxRecDepth 4000

abbrev IV := Int × Int

/-- The normals of a relation, each times its weight. -/
def mn : Nat → List IV
  | 0 => [(30790435728, 27237693144), (-14511924144, 35548589376), (-16278511584, -62786282520)]
  | 1 => [(1308956064, 1157922672), (-24285726792, 59490617568), (22976770728, -60648540240)]
  | 2 => [(51278984588, 45362178674), (-36195438708, 12815116476), (-15083545880, -58177295150)]
  | _ => [(39283018684, 34750362682), (-60573120894, 21446116618), (21290102210, -56196479300)]

def Step.cq (s : Step) : Int := match s.q with | 0 => s.c | 1 => - s.s | 2 => - s.c | _ => s.s
def Step.sq (s : Step) : Int := match s.q with | 0 => s.s | 1 => s.c | 2 => - s.s | _ => - s.c

/-- A vector in the curve's frame, times `N² + a²`. -/
def Step.tv (s : Step) (v : IV) : IV := (s.cq * v.1 + s.sq * v.2, if s.f then -(s.cq * v.2 - s.sq * v.1) else s.cq * v.2 - s.sq * v.1)
/-- The three vectors of a step. -/
def Step.vs (s : Step) : List IV := (mn s.r).map s.tv
def scale (a : Nat) (v : IV) : IV := (a * v.1, a * v.2)
/-- All the vectors of a leaf. -/
def allv (l : List (Nat × Step)) : List IV := l.flatMap fun x ↦ x.2.vs.map (scale x.1)

def pk : List IV → Int
  | [] => 0
  | v :: l => v.1 + v.2 * 2 ^ 128 + 2 ^ 256 * pk l

lemma mn_len (r : Nat) : ∃ a b c, mn r = [a, b, c] := by
  match r with
  | 0 | 1 | 2 | _ + 3 => exact ⟨_, _, _, rfl⟩

lemma iadd (a b : Int) : Int.add a b = a + b := rfl
lemma imul (a b : Int) : Int.mul a b = a * b := rfl
lemma isub (a b : Int) : Int.sub a b = a - b := rfl
lemma ineg (a : Int) : Int.neg a = - a := rfl
lemma ipos (n : Nat) : Int.ofNat n = (n : Int) := rfl

lemma pack_eq (s : Step) : s.pack = pk s.vs := by
  obtain ⟨f, q, a, r⟩ := s
  match r, f, q with
  | 0, true, 0 | 0, true, 1 | 0, true, 2 | 0, true, _ + 3 | 0, false, 0 | 0, false, 1 | 0, false, 2 | 0, false, _ + 3
  | 1, true, 0 | 1, true, 1 | 1, true, 2 | 1, true, _ + 3 | 1, false, 0 | 1, false, 1 | 1, false, 2 | 1, false, _ + 3
  | 2, true, 0 | 2, true, 1 | 2, true, 2 | 2, true, _ + 3 | 2, false, 0 | 2, false, 1 | 2, false, 2 | 2, false, _ + 3
  | _ + 3, true, 0 | _ + 3, true, 1 | _ + 3, true, 2 | _ + 3, true, _ + 3 | _ + 3, false, 0 | _ + 3, false, 1 | _ + 3, false, 2 | _ + 3, false, _ + 3 =>
    simp only [Step.pack, relV, Step.vs, mn, List.map, pk, Step.tv, Step.cq, Step.sq, iadd, imul, isub, ineg, ipos, Int.negSucc_eq, ite_true,
      Bool.false_eq_true, ite_false]
    generalize Step.c _ = c; generalize Step.s _ = s
    push_cast; ring

/-! ### The table -/

/-- A coordinate raised by 2^127. -/
def up (x : Int) : Nat := (x + 170141183460469231731687303715884105728).toNat
def Small (v : IV) : Prop := |v.1| < 170141183460469231731687303715884105728 ∧ |v.2| < 170141183460469231731687303715884105728

lemma up_cast {x : Int} (h : |x| < 170141183460469231731687303715884105728) : (up x : Int) = x + 170141183460469231731687303715884105728 := by
  rw [up, Int.toNat_of_nonneg]; have := (abs_lt.1 h).1; omega
lemma up_lt {x : Int} (h : |x| < 170141183460469231731687303715884105728) : up x < 2 ^ 128 := by
  have := up_cast h; have := (abs_lt.1 h).2; omega

def tb : List IV → Nat
  | [] => 0
  | v :: l => up v.1 + up v.2 * 2 ^ 128 + 2 ^ 256 * tb l

lemma table_eq (l : List (Nat × Step)) (h : ∀ v ∈ allv l, Small v) : table l = tb (allv l) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have ih' := ih fun v hv ↦ h v (by simp only [allv, List.flatMap_cons, List.mem_append] at hv ⊢; exact Or.inr hv)
    obtain ⟨u, v, w, e⟩ := mn_len x.2.r
    have ev : x.2.vs = [x.2.tv u, x.2.tv v, x.2.tv w] := by rw [Step.vs, e]; rfl
    have ea : allv (x :: l) = scale x.1 (x.2.tv u) :: scale x.1 (x.2.tv v) :: scale x.1 (x.2.tv w) :: allv l := by
      simp only [allv, List.flatMap_cons, ev, List.map]; rfl
    rw [ea] at h ⊢
    have h1 := h _ (by simp : scale x.1 (x.2.tv u) ∈ _); have h2 := h (scale x.1 (x.2.tv v)) (by simp); have h3 := h (scale x.1 (x.2.tv w)) (by simp)
    have key : (Int.toNat (Int.add (Int.mul (Int.ofNat x.1) x.2.pack) (Int.ofNat bias)) : Int) =
        up (scale x.1 (x.2.tv u)).1 + up (scale x.1 (x.2.tv u)).2 * 2 ^ 128 + 2 ^ 256 * (up (scale x.1 (x.2.tv v)).1 + up (scale x.1 (x.2.tv v)).2 * 2 ^ 128
          + 2 ^ 256 * (up (scale x.1 (x.2.tv w)).1 + up (scale x.1 (x.2.tv w)).2 * 2 ^ 128)) := by
      have e1 : Int.add (Int.mul (Int.ofNat x.1) x.2.pack) (Int.ofNat bias) =
          up (scale x.1 (x.2.tv u)).1 + up (scale x.1 (x.2.tv u)).2 * 2 ^ 128 + 2 ^ 256 * (up (scale x.1 (x.2.tv v)).1 + up (scale x.1 (x.2.tv v)).2 * 2 ^ 128
            + 2 ^ 256 * (up (scale x.1 (x.2.tv w)).1 + up (scale x.1 (x.2.tv w)).2 * 2 ^ 128)) := by
        rw [up_cast h1.1, up_cast h1.2, up_cast h2.1, up_cast h2.2, up_cast h3.1, up_cast h3.2, pack_eq, ev]
        simp only [pk, scale, iadd, imul, ipos, bias]; push_cast; ring
      rw [e1, Int.toNat_of_nonneg (by positivity)]
    have : (table (x :: l) : Int) = _ := rfl
    apply Int.natCast_inj.1
    simp only [table, tb, Nat.add_eq, Nat.mul_eq, Nat.pow_eq]
    rw [Nat.cast_add, key, ih']; push_cast
    rw [show (2 : Int) ^ 768 = 2 ^ 256 * 2 ^ 256 * 2 ^ 256 by rw [← pow_add, ← pow_add]]; ring

lemma get_tb (l : List IV) (h : ∀ v ∈ l, Small v) (i : Nat) (hi : i < l.length) : getX (tb l) i = up l[i].1 ∧ getY (tb l) i = up l[i].2 := by
  have gx : ∀ T i, getX T i = T / 2 ^ (256 * i) % 2 ^ 128 := fun T i ↦ by
    show (T >>> (256 * i)) % (2 ^ 128) = _; rw [Nat.shiftRight_eq_div_pow]
  have gy : ∀ T i, getY T i = T / 2 ^ (256 * i + 128) % 2 ^ 128 := fun T i ↦ by
    show (T >>> (256 * i + 128)) % (2 ^ 128) = _; rw [Nat.shiftRight_eq_div_pow]
  rw [gx, gy]
  induction l generalizing i with
  | nil => simp at hi
  | cons v l ih =>
    have hv := h v (by simp)
    have a1 := up_lt hv.1; have a2 := up_lt hv.2
    cases i with
    | zero => simp only [tb, List.getElem_cons_zero]; norm_num at a1 a2 ⊢; omega
    | succ i =>
      have := ih (fun v hv ↦ h v (by simp [hv])) i (by simpa using hi)
      have e : tb (v :: l) / 2 ^ 256 = tb l := by simp only [tb]; norm_num at a1 a2 ⊢; omega
      rw [show 256 * (i + 1) = 256 + 256 * i by ring, show 256 + 256 * i + 128 = 256 + (256 * i + 128) by ring, pow_add, pow_add, ← Nat.div_div_eq_div_mul,
        ← Nat.div_div_eq_div_mul, e]
      simpa using this

/-! ### The walk -/

/-- Each partial sum of `l`, from `(p, q)` on, satisfies `P`, where `ad` adds. -/
def Sums (P : Nat → Nat → Prop) (ad : Nat → Nat → Nat) : Nat → Nat → List (Nat × Nat) → Prop
  | _, _, [] => True
  | p, q, v :: l => P (ad p v.1) (ad q v.2) ∧ Sums P ad (ad p v.1) (ad q v.2) l

/-- The induction of `walk_spec`, for any `X`, `Y`, `Af`, `P` and `ad`. -/
lemma walk_gen {full : Nat} {X Y : Nat → Nat} {Af : Nat → Nat → Nat → Nat → Prop} {P : Nat → Nat → Prop} {ad : Nat → Nat → Nat}
    {W : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Prop} (w0 : ∀ o a b p q seen, W 0 o a b p q seen → seen = full)
    (w1 : ∀ m o a b p q seen, W (m + 1) o a b p q seen → ∃ i o', seen.testBit i = false ∧ Af a b (X i) (Y i) ∧ P (ad p (X i)) (ad q (Y i)) ∧
      W m o' (X i) (Y i) (ad p (X i)) (ad q (Y i)) (seen ||| 2 ^ i)) : ∀ (m o a b p q seen : Nat), W m o a b p q seen →
    ∃ I : List Nat, I.Nodup ∧ (∀ i ∈ I, seen.testBit i = false) ∧ (∀ j, full.testBit j = (seen.testBit j || decide (j ∈ I))) ∧
      List.IsChain (fun u v ↦ Af u.1 u.2 v.1 v.2) ((a, b) :: I.map fun i ↦ (X i, Y i)) ∧ Sums P ad p q (I.map fun i ↦ (X i, Y i)) := by
  intro m
  induction m with
  | zero =>
    intro o a b p q seen h
    have := w0 _ _ _ _ _ _ h
    subst this; exact ⟨[], by simp, by simp, by simp, by simp, trivial⟩
  | succ m ih =>
    intro o a b p q seen h
    obtain ⟨i, o', si, ha, hn, h⟩ := w1 _ _ _ _ _ _ _ h
    obtain ⟨I, h1, h2, h3, h4, h5⟩ := ih _ _ _ _ _ _ h
    have bit : ∀ j, (seen ||| 2 ^ i).testBit j = (seen.testBit j || decide (i = j)) := by
      intro j; rw [Nat.testBit_or, Nat.testBit_two_pow]
    refine ⟨i :: I, ?_, ?_, ?_, ?_, ?_⟩
    · refine List.nodup_cons.2 ⟨fun hc ↦ ?_, h1⟩
      have := h2 i hc; rw [bit] at this; simp at this
    · intro j hj
      rcases List.mem_cons.1 hj with rfl | hj
      · exact si
      · have := h2 j hj; rw [bit] at this; exact (Bool.or_eq_false_iff.1 this).1
    · intro j; rw [h3 j, bit]
      by_cases e : i = j
      · subst e; simp
      · have e' : ¬ j = i := fun h ↦ e h.symm
        simp [e, e']
    · simp only [List.map_cons]; exact List.isChain_cons_cons.2 ⟨ha, h4⟩
    · exact ⟨hn, h5⟩

lemma walk_succ (T R2 full m : Nat) : walk T R2 full (m + 1) = walkStep T R2 (walk T R2 full m) := rfl

lemma and_of {a b : Bool} (h : Bool.and a b = true) : a = true ∧ b = true := by cases a <;> cases b <;> simp_all

lemma bit_of {s i : Nat} (h : Nat.beq (Nat.land 1 (Nat.shiftRight s i)) 0 = true) : s.testBit i = false := by
  have : (1 &&& (s >>> i)) = 0 := Nat.eq_of_beq_eq_true h
  simp [Nat.testBit, this]
lemma lor_eq (s i : Nat) : Nat.lor s (Nat.pow 2 i) = s ||| 2 ^ i := rfl

lemma walkStep_spec {T R2 : Nat} {k : Nat → Nat → Nat → Nat → Nat → Nat → Bool} {o a b p q seen : Nat} (h : walkStep T R2 k o a b p q seen = true) :
    ∃ i, seen.testBit i = false ∧ after a b (getX T i) (getY T i) = true ∧ near R2 (adv p (getX T i)) (adv q (getY T i)) = true ∧
      k (Nat.div o 64) (getX T i) (getY T i) (adv p (getX T i)) (adv q (getY T i)) (Nat.lor seen (Nat.pow 2 i)) = true := by
  unfold walkStep at h
  obtain ⟨h1, h⟩ := and_of h
  obtain ⟨h2, h⟩ := and_of h
  obtain ⟨h3, h⟩ := and_of h
  exact ⟨Nat.mod o 64, bit_of h1, h2, h3, h⟩

lemma walk_zero {T R2 full o a b p q seen : Nat} (h : walk T R2 full 0 o a b p q seen = true) : seen = full := Nat.eq_of_beq_eq_true h

lemma walk_spec {T R2 full m o a b p q seen : Nat} (h : walk T R2 full m o a b p q seen = true) :
    ∃ I : List Nat, I.Nodup ∧ (∀ i ∈ I, seen.testBit i = false) ∧ (∀ j, full.testBit j = (seen.testBit j || decide (j ∈ I))) ∧
      List.IsChain (fun u v ↦ after u.1 u.2 v.1 v.2 = true) ((a, b) :: I.map fun i ↦ (getX T i, getY T i)) ∧
      Sums (fun p q ↦ near R2 p q = true) adv p q (I.map fun i ↦ (getX T i, getY T i)) :=
  walk_gen (X := getX T) (Y := getY T) (Af := fun a b x y ↦ after a b x y = true) (P := fun p q ↦ near R2 p q = true) (ad := adv)
    (W := fun m o a b p q seen ↦ walk T R2 full m o a b p q seen = true) (fun _ _ _ _ _ _ h ↦ walk_zero h)
    (fun m o a b p q seen h ↦ by
      simp only [walk_succ] at h
      obtain ⟨i, h1, h2, h3, h4⟩ := walkStep_spec h
      rw [lor_eq] at h4
      exact ⟨i, _, h1, h2, h3, h4⟩) m o a b p q seen h

/-! ### Without the raising -/

def Lo (v : IV) : Prop := v.2 < 0 ∨ v.2 = 0 ∧ v.1 < 0
/-- `v` is not before `u` by angle. -/
def Before (u v : IV) : Prop := (¬ Lo u ∧ Lo v) ∨ ((Lo u ↔ Lo v) ∧ 0 ≤ u.1 * v.2 - u.2 * v.1)

lemma lower_iff {v : IV} (h : Small v) : lower (up v.1) (up v.2) = true ↔ Lo v := by
  have h1 := up_cast h.1; have h2 := up_cast h.2
  unfold lower Lo B
  split
  · rename_i e; have := Nat.not_le_of_not_ble_eq_true (by rw [e]; simp); simp only [true_iff]; omega
  · rename_i e; have e := Nat.le_of_ble_eq_true e
    split
    · rename_i e'; have := Nat.ne_of_beq_eq_false e'; simp only [Bool.false_eq_true, false_iff]; omega
    · rename_i e'; have := Nat.eq_of_beq_eq_true e'
      constructor
      · intro h; have := Nat.le_of_ble_eq_true h; simp only [Nat.succ_eq_add_one] at this; omega
      · intro h; apply Nat.ble_eq_true_of_le; simp only [Nat.succ_eq_add_one]; omega

lemma after_before {u v : IV} (hu : Small u) (hv : Small v) (h : after (up u.1) (up u.2) (up v.1) (up v.2) = true) : Before u v := by
  have cr : Nat.ble (Nat.add (Nat.mul (up u.2) (up v.1)) (Nat.mul B (Nat.add (up u.1) (up v.2))))
      (Nat.add (Nat.mul (up u.1) (up v.2)) (Nat.mul B (Nat.add (up u.2) (up v.1)))) = true → 0 ≤ u.1 * v.2 - u.2 * v.1 := by
    intro h
    have h := Nat.le_of_ble_eq_true h
    simp only [Nat.add_eq, Nat.mul_eq] at h
    zify at h
    rw [up_cast hu.1, up_cast hu.2, up_cast hv.1, up_cast hv.2] at h
    simp only [B] at h; push_cast at h; nlinarith
  have lu := lower_iff hu; have lv := lower_iff hv
  unfold after at h
  split at h
  · rename_i e; rw [e] at lu; simp only [Bool.false_eq_true, false_iff] at lu
    split at h
    · rename_i e'; exact Or.inl ⟨lu, lv.1 e'⟩
    · rename_i e'; rw [e'] at lv; simp only [Bool.false_eq_true, false_iff] at lv
      exact Or.inr ⟨iff_of_false lu lv, cr h⟩
  · rename_i e; have lu := lu.1 e
    split at h
    · simp at h
    · rename_i e'; have lv := lv.1 e'; exact Or.inr ⟨iff_of_true lu lv, cr h⟩

lemma near_iff {R p q : Nat} (hR : R < B) (h : near (R * R) p q = true) :
    ((p : Int) - B) ^ 2 + ((q : Int) - B) ^ 2 ≤ (R : Int) ^ 2 ∧ 0 < p ∧ 0 < q := by
  have h := Nat.le_of_ble_eq_true h
  simp only [Nat.add_eq, Nat.mul_eq] at h
  zify at h
  have h' : ((p : Int) - B) ^ 2 + ((q : Int) - B) ^ 2 ≤ (R : Int) ^ 2 := by nlinarith
  have hR' : (R : Int) < B := by exact_mod_cast hR
  have R0 : (0 : Int) ≤ R := by positivity
  refine ⟨h', ?_, ?_⟩ <;> rw [Nat.pos_iff_ne_zero] <;> rintro rfl
  · have := sq_nonneg ((q : Int) - B); push_cast at h'; nlinarith
  · have := sq_nonneg ((p : Int) - B); push_cast at h'; nlinarith

/-- The partial sums of `l`, from `s` on, are at most `R` long. -/
def Within (R : Int) : IV → List IV → Prop
  | _, [] => True
  | s, v :: l => (s.1 + v.1) ^ 2 + (s.2 + v.2) ^ 2 ≤ R ^ 2 ∧ Within R (s.1 + v.1, s.2 + v.2) l

lemma within_of (R : Nat) (hR : R < B) : ∀ (l : List IV) (p q : Nat), (∀ v ∈ l, Small v) → Sums (fun p q ↦ near (R * R) p q = true) adv p q (l.map fun v ↦ (up v.1, up v.2)) →
    Within R ((p : Int) - B, (q : Int) - B) l
  | [], _, _, _, _ => trivial
  | v :: l, p, q, h, hs => by
    have hv := h v (by simp)
    obtain ⟨h1, h2⟩ := hs
    simp only at h1 h2
    obtain ⟨n1, n2, n3⟩ := near_iff hR h1
    have e1 := up_cast hv.1; have e2 := up_cast hv.2
    have ih := within_of R hR l _ _ (fun v hv ↦ h v (by simp [hv])) h2
    have c1 : (adv p (up v.1) : Int) - B = (p : Int) - B + v.1 := by simp only [adv, Nat.sub_eq, Nat.add_eq, B] at n2 ⊢; omega
    have c2 : (adv q (up v.2) : Int) - B = (q : Int) - B + v.2 := by simp only [adv, Nat.sub_eq, Nat.add_eq, B] at n3 ⊢; omega
    rw [c1, c2] at n1 ih
    exact ⟨n1, ih⟩

/-! ### Sizes -/

lemma allv_len (l : List (Nat × Step)) : (allv l).length = len3 l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨u, v, w, e⟩ := mn_len x.2.r
    have : (x.2.vs.map (scale x.1)).length = 3 := by rw [Step.vs, e]; rfl
    simp only [allv, List.flatMap_cons, List.length_append] at ih ⊢
    rw [this, ih]; simp only [len3, Nat.add_eq]; omega

lemma mn_small (r : Nat) : ∀ v ∈ mn r, |v.1| ≤ 68719476736 ∧ |v.2| ≤ 68719476736 := by
  match r with
  | 0 | 1 | 2 | _ + 3 => simp only [mn]; decide

lemma sq_sub (a : Int) (m : Nat) : Int.subNatNat m (Nat.mul (Int.natAbs a) (Int.natAbs a)) = m - a * a := by
  simp only [Int.subNatNat_eq_coe, Nat.mul_eq, Nat.cast_mul, Int.natCast_natAbs, abs_mul_abs_self]

lemma step_small (s : Step) (h : s.a' ≤ 8192) : |s.c| ≤ 33554432 ∧ |s.s| ≤ 33554432 := by
  have ea : s.a = (s.a' : Int) - 4096 := by rw [Step.a, Int.subNatNat_eq_coe]; rfl
  have b1 : -4096 ≤ s.a := by omega
  have b2 : s.a ≤ 4096 := by omega
  have ec : s.c = 16777216 - s.a * s.a := sq_sub s.a 16777216
  have es : s.s = 8192 * s.a := rfl
  rw [ec, es]; constructor <;> rw [abs_le] <;> constructor <;> nlinarith

lemma small_of (x : Nat × Step) (h : x.2.a' ≤ 8192) (hw : x.1 ≤ 65535) : ∀ v ∈ x.2.vs.map (scale x.1), Small v := by
  intro v hv
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
  obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hu
  obtain ⟨n1, n2⟩ := mn_small _ n hn
  obtain ⟨c1, c2⟩ := step_small x.2 h
  have cq : |x.2.cq| ≤ 33554432 := by unfold Step.cq; split; exacts [c1, (abs_neg _).trans_le c2, (abs_neg _).trans_le c1, c2]
  have sq : |x.2.sq| ≤ 33554432 := by unfold Step.sq; split; exacts [c2, c1, (abs_neg _).trans_le c2, (abs_neg _).trans_le c1]
  have pr : ∀ {a b : Int}, |a| ≤ 33554432 → |b| ≤ 68719476736 → |a * b| ≤ 33554432 * 68719476736 := by
    intro a b ha hb; rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) (by norm_num)
  have b1 := pr cq n1; have b2 := pr cq n2; have b3 := pr sq n1; have b4 := pr sq n2
  have fin : ∀ {t : Int}, |t| ≤ 2 * (33554432 * 68719476736) → |(x.1 : Int) * t| < 170141183460469231731687303715884105728 := by
    intro t ht
    have : (x.1 : Int) ≤ 65535 := by exact_mod_cast hw
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : Int) ≤ x.1)]
    calc _ ≤ (65535 : Int) * (2 * (33554432 * 68719476736)) := mul_le_mul this ht (abs_nonneg _) (by norm_num)
      _ < _ := by norm_num
  refine ⟨fin ?_, fin ?_⟩ <;> simp only [Step.tv]
  · rw [abs_le] at *; constructor <;> linarith [b1.1, b1.2, b4.1, b4.2]
  · split <;> rw [abs_le] at * <;> constructor <;> linarith [b2.1, b2.2, b3.1, b3.2]

lemma kept_mem {l : List Step} {w : Nat} {x : Nat × Step} (h : x ∈ kept l w) : x.2 ∈ l ∧ 1 ≤ x.1 ∧ x.1 ≤ 65535 := by
  induction l generalizing w with
  | nil => simp [kept] at h
  | cons s l ih =>
    unfold kept at h
    split at h
    · have := ih h; exact ⟨by simp [this.1], this.2⟩
    · rename_i n e
      rcases List.mem_cons.1 h with rfl | h
      · have : w % 65536 = n + 1 := e
        refine ⟨by simp, ?_, ?_⟩ <;> simp only [Nat.succ_eq_add_one] <;> omega
      · have := ih h; exact ⟨by simp [this.1], this.2⟩

/-- What `leafOk` says. -/
theorem leafOk_spec {l : List (Nat × Step)} (hl : ∀ x ∈ l, x.2.a' ≤ 8192 ∧ x.1 ≤ 65535) {o p q : Nat} (h : leafOk l o p q = true) :
    ∃ (R : Nat) (L : List IV) (z : IV), 1 ≤ R ∧ R * 10328473600 ≤ force l * 10000 ∧ L.Perm (allv l) ∧ L.IsChain Before ∧ Within R z L := by
  have sm : ∀ v ∈ allv l, Small v := by
    intro v hv; obtain ⟨x, hx, hv⟩ := List.mem_flatMap.1 hv
    exact small_of x (hl x hx).1 (hl x hx).2 v hv
  unfold leafOk at h
  simp only at h
  set R := Nat.div (Nat.mul (force l) 10000) 10328473600 with hR
  split at h
  · simp at h
  rename_i h1
  split at h
  · simp at h
  rename_i h2
  have h1 := Nat.le_of_ble_eq_true h1
  have h2 : R < B := Nat.le_of_ble_eq_true h2
  obtain ⟨I, nd, -, bits, ch, su⟩ := walk_spec h
  rw [table_eq l sm] at ch su
  have mem : ∀ j, j ∈ I ↔ j < (allv l).length := by
    intro j; have := bits j
    rw [show Nat.sub (Nat.pow 2 (len3 l)) 1 = 2 ^ (allv l).length - 1 by rw [allv_len]; rfl, Nat.testBit_two_pow_sub_one] at this
    simpa using this.symm
  let L := I.map fun i ↦ (allv l).getD i (0, 0)
  have perm : L.Perm (allv l) := by
    have p1 : I.Perm (List.range (allv l).length) := (List.perm_ext_iff_of_nodup nd List.nodup_range).2 fun j ↦ by rw [mem, List.mem_range]
    have p2 := p1.map fun i ↦ (allv l).getD i (0, 0)
    have : (List.range (allv l).length).map (fun i ↦ (allv l).getD i (0, 0)) = allv l := by
      apply List.ext_getElem
      · simp
      · intro i h1 h2; simp [List.getElem?_eq_getElem h2]
    rwa [this] at p2
  have smL : ∀ v ∈ L, Small v := fun v hv ↦ sm v (perm.mem_iff.1 hv)
  have e : I.map (fun i ↦ (getX (tb (allv l)) i, getY (tb (allv l)) i)) = L.map fun v ↦ (up v.1, up v.2) := by
    simp only [L, List.map_map]
    refine List.map_congr_left fun i hi ↦ ?_
    have hi := (mem i).1 hi
    have := get_tb _ sm i hi
    simp [this.1, this.2, hi]
  rw [e] at ch su
  refine ⟨R, L, ((p : Int) - B, (q : Int) - B), h1, Nat.div_mul_le_self _ _, perm, ?_, within_of R h2 L p q smL su⟩
  have ch := ch.tail
  simp only [List.tail_cons, List.isChain_map] at ch
  exact List.IsChain.imp_of_mem_imp (fun u v hu hv h ↦ after_before (smL u hu) (smL v hv) h) ch

end SmallCover
