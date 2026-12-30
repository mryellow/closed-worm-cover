module

public import TwoCuts.Facts

@[expose] public section

/-! What the sums of a leaf say: its rows, its convexities and its widths (`docs/0010` §8). -/

open Finset
namespace TwoCuts

variable {h : ℕ → ℝ}

/-! ### Rows -/

/-- The sums of the relations, with the held sines. -/
noncomputable def held (h : ℕ → ℝ) (x t p : ℕ) : ℕ → ℝ
  | 0 => 2 ^ 48 * wd h x
  | 1 => 2 ^ 48 * wd h t
  | 2 => 2 ^ 48 * wd h p
  | 3 => cA * h p + (cB * h (x + 1152) + cC * h (t + 1152))
  | _ => cA * h (p + 1152) + (cB * h x + cC * h t)

lemma one_cast : (one : ℝ) = 2 ^ 48 := by unfold one; norm_num

lemma rep_wd (per : ∀ y, h (y + 2304) = h y) (y : ℕ) : Rep h (term one y + term one (y + 1152)) (2 ^ 48 * wd h y) (3 * 2 ^ 48) := by
  have r := ((rep_term per one y).add (rep_term per one (y + 1152))).mono (show one + one ≤ 3 * 2 ^ 48 by unfold one; norm_num)
  have e : (one : ℝ) * h y + one * h (y + 1152) = 2 ^ 48 * wd h y := by rw [one_cast, wd]; ring
  rwa [e] at r
lemma rep_cut (per : ∀ y, h (y + 2304) = h y) (a b c : ℕ) : Rep h (term cA a + (term cB b + term cC c)) (cA * h a + (cB * h b + cC * h c)) (3 * 2 ^ 48) :=
  ((rep_term per cA a).add ((rep_term per cB b).add (rep_term per cC c))).mono (by unfold cA cB cC; norm_num)
lemma rep_terms (per : ∀ y, h (y + 2304) = h y) (x t p : ℕ) : ∀ i, Rep h (terms x t p i) (held h x t p i) (3 * 2 ^ 48)
  | 0 => rep_wd per x
  | 1 => rep_wd per t
  | 2 => rep_wd per p
  | 3 => rep_cut per p (x + 1152) (t + 1152)
  | _ + 4 => rep_cut per (p + 1152) x t
lemma stepTerms_eq (s : Step) (i : ℕ) : stepTerms s i = terms s.x s.t s.p i := by
  obtain ⟨x, f, k⟩ := s; cases f <;> rfl

/-- What a row says, with the held numbers and its allowance for their errors. -/
def RowOk (v : ℝ) (q : Bool) (z : ℕ) : Prop := (q = true → (z : ℝ) - 3 * 2 ^ 40 ≤ 2 ^ 40 * v) ∧ (q = false → 2 ^ 40 * v ≤ z + 3 * 2 ^ 40)

lemma cut_err (F : Facts h) (a b c : ℕ) : |2 ^ 48 * (sn 544 * h a + (sn 224 * h b + sn 320 * h c)) - (cA * h a + (cB * h b + cC * h c))| ≤ 3 / 2 := by
  have e1 := cA_err; have e2 := cB_err; have e3 := cC_err
  rw [show 2 ^ 48 * (sn 544 * h a + (sn 224 * h b + sn 320 * h c)) - (cA * h a + (cB * h b + cC * h c))
    = (sn 544 * 2 ^ 48 - cA) * h a + (sn 224 * 2 ^ 48 - cB) * h b + (sn 320 * 2 ^ 48 - cC) * h c by ring]
  have k : ∀ (d : ℝ) y, |d| ≤ 1 → |d * h y| ≤ 1 / 2 := fun d y hd ↦ by
    rw [abs_mul, abs_of_nonneg (F.nonneg y)]
    calc |d| * h y ≤ 1 * h y := mul_le_mul_of_nonneg_right hd (F.nonneg y)
      _ ≤ 1 / 2 := by rw [one_mul]; exact F.half y
  have a1 := abs_le.1 (k _ a e1); have a2 := abs_le.1 (k _ b e2); have a3 := abs_le.1 (k _ c e3)
  rw [abs_le]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]

lemma no_ok {x t p : ℕ} (H : Open h x t p) : ∀ i, (no i).1 = false ∧ RowOk (held h x t p (no i).2.1) false (no i).2.2
  | 0 => ⟨rfl, fun q ↦ absurd q (by simp), fun _ ↦ by change (2:ℝ) ^ 40 * (2 ^ 48 * wd h x) ≤ rW + 3 * 2 ^ 40; rw [rW_eq]; linarith [H.1]⟩
  | 1 => ⟨rfl, fun q ↦ absurd q (by simp), fun _ ↦ by change (2:ℝ) ^ 40 * (2 ^ 48 * wd h t) ≤ rH + 3 * 2 ^ 40; rw [rH_eq]; linarith [H.2.1]⟩
  | _ + 2 => ⟨rfl, fun q ↦ absurd q (by simp), fun _ ↦ by change (2:ℝ) ^ 40 * (2 ^ 48 * wd h p) ≤ rV + 3 * 2 ^ 40; rw [rV_eq]; linarith [H.2.2]⟩

lemma row_ok (F : Facts h) {x t p k : ℕ} (H : Child h x t p k) (j : ℕ) : RowOk (held h x t p (row k j).2.1) (row k j).1 (row k j).2.2 := by
  have cE := abs_le.1 (cut_err F p (x + 1152) (t + 1152)); have cF := abs_le.1 (cut_err F (p + 1152) x t)
  have t1 := abs_le.1 T1_err; have t2 := abs_le.1 T2_err
  have pE : 2 ^ 88 * EE h x t p = 2 ^ 40 * (2 ^ 48 * (sn 544 * h p + (sn 224 * h (x + 1152) + sn 320 * h (t + 1152)))) := by unfold EE; ring
  have pF : 2 ^ 88 * FF h x t p = 2 ^ 40 * (2 ^ 48 * (sn 544 * h (p + 1152) + (sn 224 * h x + sn 320 * h t))) := by unfold FF; ring
  have lE : ∀ c, c < EE h x t p → 2 ^ 88 * c ≤ 2 ^ 40 * held h x t p 3 + 3 / 2 * 2 ^ 40 := fun c hc ↦ by simp only [held]; linarith [cE.1, cE.2]
  have lF : ∀ c, c < FF h x t p → 2 ^ 88 * c ≤ 2 ^ 40 * held h x t p 4 + 3 / 2 * 2 ^ 40 := fun c hc ↦ by simp only [held]; linarith [cF.1, cF.2]
  have uE : ∀ c, EE h x t p ≤ c → 2 ^ 40 * held h x t p 3 ≤ 2 ^ 88 * c + 3 / 2 * 2 ^ 40 := fun c hc ↦ by simp only [held]; linarith [cE.1, cE.2]
  have uF : ∀ c, FF h x t p ≤ c → 2 ^ 40 * held h x t p 4 ≤ 2 ^ 88 * c + 3 / 2 * 2 ^ 40 := fun c hc ↦ by simp only [held]; linarith [cF.1, cF.2]
  have yes : ∀ {v : ℝ} {z : ℕ}, (z : ℝ) - 3 * 2 ^ 40 ≤ 2 ^ 40 * v → RowOk v true z := fun l ↦ ⟨fun _ ↦ l, fun q ↦ absurd q (by simp)⟩
  have nay : ∀ {v : ℝ} {z : ℕ}, 2 ^ 40 * v ≤ z + 3 * 2 ^ 40 → RowOk v false z := fun l ↦ ⟨fun q ↦ absurd q (by simp), fun _ ↦ l⟩
  have nn : Open h x t p → ∀ i, RowOk (held h x t p (no i).2.1) (no i).1 (no i).2.2 := fun O i ↦ by rw [(no_ok O i).1]; exact (no_ok O i).2
  match k, j, H with
  | 0, _, H => exact yes (v := held h x t p 0) (z := rW) (by simp only [Child] at H; simp only [held]; rw [rW_eq]; linarith)
  | 1, 0, H => exact yes (v := held h x t p 1) (z := rH) (by simp only [Child] at H; simp only [held]; rw [rH_eq]; linarith [H.1])
  | 1, _ + 1, H => exact nay (v := held h x t p 0) (z := rW) (by simp only [Child] at H; simp only [held]; rw [rW_eq]; linarith [H.2])
  | 2, 0, H => exact yes (v := held h x t p 2) (z := rV) (by simp only [Child] at H; simp only [held]; rw [rV_eq]; linarith [H.1])
  | 2, 1, H => exact nay (v := held h x t p 0) (z := rW) (by simp only [Child] at H; simp only [held]; rw [rW_eq]; linarith [H.2.1])
  | 2, _ + 2, H => exact nay (v := held h x t p 1) (z := rH) (by simp only [Child] at H; simp only [held]; rw [rH_eq]; linarith [H.2.2])
  | 3, 0, H => exact yes (v := held h x t p 3) (z := T1) (by linarith [lE _ H.1, t1.1, t1.2])
  | 3, 1, H => exact yes (v := held h x t p 4) (z := T1) (by linarith [lF _ H.2.1, t1.1, t1.2])
  | 3, i + 2, H => exact nn H.2.2 i
  | 4, 0, H => exact yes (v := held h x t p 3) (z := T2) (by linarith [lE _ H.1, t2.1, t2.2])
  | 4, 1, H => exact nay (v := held h x t p 4) (z := T1) (by linarith [uF _ H.2.1, t1.1, t1.2])
  | 4, i + 2, H => exact nn H.2.2 i
  | _ + 5, 0, H => exact yes (v := held h x t p 4) (z := T2) (by linarith [lF _ H.1, t2.1, t2.2])
  | _ + 5, 1, H => exact nay (v := held h x t p 3) (z := T1) (by linarith [uE _ H.2.1, t1.1, t1.2])
  | _ + 5, i + 2, H => exact nn H.2.2 i

/-! ### The sums so far -/

/-- The sums hold coefficients of h, and what they say is true. -/
def Inv (h : ℕ → ℝ) (a : Sum) : Prop :=
  ∃ vp vn, Rep h a.p vp (3 * 2 ^ 48 * a.t) ∧ Rep h a.n vn (3 * 2 ^ 48 * a.t) ∧ (a.rp : ℝ) - a.rn - 2 ^ 40 * a.e ≤ 2 ^ 40 * (vp - vn)

lemma inv_zero : Inv h ⟨0, 0, 0, 0, 0, 0⟩ := ⟨0, 0, rep_zero, rep_zero, by simp⟩

lemma addStep_inv (F : Facts h) {a : Sum} (I : Inv h a) (j w : ℕ) {o : Option Step} (ho : ∀ s, o = some s → Holds h s) : Inv h (addStep j w a o) := by
  match o, ho with
  | none, _ => exact I
  | some s, ho =>
    cases hb : Nat.blt j (count s.k) with
    | false => simp only [addStep, hb]; exact I
    | true =>
    simp only [addStep, hb]
    have R := row_ok F (ho s rfl) j
    obtain ⟨p, n, rp, rn, e, t⟩ := a
    obtain ⟨vp, vn, h1, h2, h3⟩ := I
    simp only at h1 h2 h3
    have T := (rep_terms F.per s.x s.t s.p (row s.k j).2.1).mul w
    rw [← stepTerms_eq] at T
    have hw : (0:ℝ) ≤ w := Nat.cast_nonneg w
    change Inv h (addRow (row s.k j) s w ⟨p, n, rp, rn, e, t⟩)
    generalize row s.k j = q at R T
    obtain ⟨b, i, z⟩ := q
    cases b with
    | true =>
      refine ⟨vp + w * held h s.x s.t s.p i, vn, (h1.add T).mono (le_of_eq (by change _ = 3 * 2 ^ 48 * (t + w); ring)), h2.mono (Nat.mul_le_mul_left _ (Nat.le_add_right t w)), ?_⟩
      have r := mul_le_mul_of_nonneg_left (R.1 rfl) hw
      change ((rp + w * z : ℕ) : ℝ) - rn - 2 ^ 40 * ((e + 3 * w : ℕ) : ℝ) ≤ _
      push_cast; simp only at r; linarith
    | false =>
      refine ⟨vp, vn + w * held h s.x s.t s.p i, h1.mono (Nat.mul_le_mul_left _ (Nat.le_add_right t w)), (h2.add T).mono (le_of_eq (by change _ = 3 * 2 ^ 48 * (t + w); ring)), ?_⟩
      have r := mul_le_mul_of_nonneg_left (R.2 rfl) hw
      change (rp : ℝ) - ((rn + w * z : ℕ) : ℝ) - 2 ^ 40 * ((e + 3 * w : ℕ) : ℝ) ≤ _
      push_cast; simp only at r; linarith

lemma nth_mem : ∀ (l : List Step) (n : ℕ) (s : Step), nth l n = some s → s ∈ l
  | [], _, _, h => by simp [nth] at h
  | a :: l, 0, s, h => by simp only [nth, Option.some.injEq] at h; rw [h]; exact List.mem_cons_self
  | a :: l, n + 1, s, h => List.mem_cons_of_mem _ (nth_mem l n s h)

lemma rows_inv (F : Facts h) {l : List Step} (hl : ∀ s ∈ l, Holds h s) (n : ℕ) : ∀ r a, Inv h a → Inv h (rows l n r a) := by
  induction n with
  | zero => intro r a I; exact I
  | succ n ih => intro r a I; exact ih _ _ (addStep_inv F I _ _ fun s e ↦ hl s (nth_mem _ _ _ e))

/-- Convexity with the held sines. -/
lemma conv_held (F : Facts h) {y a b : ℕ} (hab : a + b ≤ 32) : (sine (a + b) : ℝ) * h (y + a) ≤ sine b * h y + sine a * h (y + a + b) + 2 := by
  have c := F.conv y a b hab
  have e1 := abs_le.1 (sn_err hab); have e2 := abs_le.1 (sn_err (show b ≤ 32 by omega)); have e3 := abs_le.1 (sn_err (show a ≤ 32 by omega))
  have m1 := mul_le_mul_of_nonneg_right e1.1 (F.nonneg (y + a)); have m2 := mul_le_mul_of_nonneg_right e2.2 (F.nonneg y)
  have m3 := mul_le_mul_of_nonneg_right e3.2 (F.nonneg (y + a + b))
  have := F.half (y + a); have := F.half y; have := F.half (y + a + b)
  have c' := mul_le_mul_of_nonneg_left c (by positivity : (0:ℝ) ≤ 2 ^ 48)
  linarith
lemma sine_lt (k : ℕ) : sine k < 2 ^ 48 := Nat.mod_lt _ (by norm_num)

lemma addConv_inv (F : Facts h) {a : Sum} (I : Inv h a) (y c d w : ℕ) : Inv h (addConv y c d w a) := by
  obtain ⟨p, n, rp, rn, e, t⟩ := a
  cases hb : Nat.ble (Nat.add c d) 32 with
  | false => simp only [addConv, hb]; exact I
  | true =>
    simp only [addConv, hb]
    have cd : c + d ≤ 32 := Nat.le_of_ble_eq_true hb
    obtain ⟨vp, vn, h1, h2, h3⟩ := I
    simp only at h1 h2 h3
    have T1 := (rep_term F.per (w * sine d) (y + 2304 - c)).add (rep_term F.per (w * sine c) (y + d))
    have T2 := rep_term F.per (w * sine (c + d)) y
    have b1 := Nat.mul_le_mul_left w (sine_lt d).le; have b2 := Nat.mul_le_mul_left w (sine_lt c).le; have b3 := Nat.mul_le_mul_left w (sine_lt (c + d)).le
    refine ⟨_, _, (h1.add T1).mono (by change _ ≤ 3 * 2 ^ 48 * (t + w); omega), (h2.add T2).mono (by change _ ≤ 3 * 2 ^ 48 * (t + w); omega), ?_⟩
    have k := conv_held F (y := y + 2304 - c) cd
    rw [show y + 2304 - c + c = y + 2304 by omega, F.per, show y + 2304 + d = y + d + 2304 by omega, F.per] at k
    have r := mul_le_mul_of_nonneg_left k (Nat.cast_nonneg w : (0:ℝ) ≤ w)
    change (rp : ℝ) - rn - 2 ^ 40 * ((e + 2 * w : ℕ) : ℝ) ≤ _
    push_cast; linarith
lemma convs_inv (F : Facts h) (n : ℕ) : ∀ r a, Inv h a → Inv h (convs n r a) := by
  induction n with
  | zero => intro r a I; exact I
  | succ n ih => intro r a I; exact ih _ _ (addConv_inv F I _ _ _ _)

/-- A step that adds `A` and `B`, for any numbers: with the true terms in their place Lean would work them out. -/
lemma width_step {p n rp rn e t w o A B : ℕ} {a b : ℝ} (b0 : o ≤ 2 ^ 48) (I : Inv h ⟨p, n, rp, rn, e, t⟩)
    (T1 : Rep h A a (w * o + w * o)) (T2 : Rep h B b (w * o + w * o)) (l : b ≤ a) : Inv h ⟨p + A, n + B, rp, rn, e, t + w⟩ := by
  obtain ⟨vp, vn, h1, h2, h3⟩ := I
  have k := Nat.mul_le_mul_left w b0
  have k' : 3 * 2 ^ 48 * t + (w * o + w * o) ≤ 3 * 2 ^ 48 * (t + w) := by omega
  refine ⟨vp + a, vn + b, (h1.add T1).mono k', (h2.add T2).mono k', ?_⟩
  simp only at h3 ⊢; linarith
lemma one_le : one ≤ 2 ^ 48 := by unfold one; norm_num
lemma rep_two (per : ∀ y, h (y + 2304) = h y) (c y z : ℕ) : Rep h (term c y + term c z) (c * h y + c * h z) (c + c) := (rep_term per c y).add (rep_term per c z)
lemma width_real (F : Facts h) (c j : ℕ) : (c : ℝ) * h 0 + c * h 1152 ≤ c * h (16 * j) + c * h (16 * j + 1152) := by
  rw [← mul_add, ← mul_add]; exact mul_le_mul_of_nonneg_left (F.width j) (Nat.cast_nonneg c)

attribute [local irreducible] term one in
lemma addWidth_inv (F : Facts h) {a : Sum} (I : Inv h a) (j w : ℕ) : Inv h (addWidth j w a) :=
  width_step (o := one) (A := term (w * one) (16 * j) + term (w * one) (16 * j + 1152)) (B := term (w * one) 0 + term (w * one) 1152)
    one_le I (rep_two F.per (w * one) (16 * j) (16 * j + 1152)) (rep_two F.per (w * one) 0 1152) (width_real F (w * one) j)
/-- What each step keeps, the loop keeps. It is said for any step, so that Lean does not open the step. -/
lemma loop_inv (P : Sum → Prop) (sh : ℕ → ℕ) (st : ℕ → Sum → Sum) (hs : ∀ r a, P a → P (st r a)) (n : ℕ) :
    ∀ r a, P a → P (Nat.rec (motive := fun _ ↦ ℕ → Sum → Sum) (fun _ a ↦ a) (fun _ k r a ↦ k (sh r) (st r a)) n r a) := by
  induction n with
  | zero => intro r a I; exact I
  | succ n ih => intro r a I; exact ih _ _ (hs r a I)
lemma widths_inv (F : Facts h) (n : ℕ) : ∀ r a, Inv h a → Inv h (widths n r a) := by
  unfold widths
  exact loop_inv (Inv h) (fun r ↦ Nat.shiftRight r 51) (fun r a ↦ addWidth (Nat.mod r 128) (Nat.mod (Nat.shiftRight r 7) 17592186044416) a) (fun r _ I ↦ addWidth_inv F I _ _) n

end TwoCuts
