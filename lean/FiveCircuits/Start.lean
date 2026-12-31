module

public import FiveCircuits.Shift
public import FiveCircuits.Area
public import TwoCuts.Start

@[expose] public section

/-! From a closed curve of length 1 to the function h of the tree, and from the tree to the cover (`docs/0012` §4, §6, §7). -/

open Set Finset SmallCover
namespace FiveCircuits
open TwoCuts (sn Facts sn_pos on exists_iso e_cut facts_of_curve sum_shift)

/-! ### A curve with no copy is stopped at each angle -/

/-- The normals at 0 and 87.5 degrees give those of the two cuts. -/
lemma cut_eq (X : ℝ) (f : Bool) {a b : ℝ} (ha : Real.sin a ≠ 0) :
    e (on f X b) = (Real.sin (a - b) / Real.sin a) • e X + (Real.sin b / Real.sin a) • e (on f X a) := by
  have key : Real.sin a • e (on f X b) = Real.sin (a - b) • e X + Real.sin b • e (on f X a) := by
    cases f with
    | false => exact e_cut X a b
    | true =>
      simp only [on]
      have k := e_cut X (-a) (-b)
      rw [show -a - -b = -(a - b) by ring, Real.sin_neg, Real.sin_neg, Real.sin_neg, ← sub_eq_add_neg, ← sub_eq_add_neg] at k
      have := congrArg Neg.neg k
      simpa only [neg_smul, neg_neg, neg_add] using this
  have := congrArg ((Real.sin a)⁻¹ • ·) key
  simp only [smul_add, smul_smul, inv_mul_cancel₀ ha, one_smul] at this
  rw [this, div_eq_inv_mul, div_eq_inv_mul]

lemma sq_sines : sn 320 ^ 2 - sn 240 ^ 2 = sn 560 * sn 80 := by
  have a := Real.sin_sq_add_cos_sq (Real.pi / 1152 * 320); have b := Real.sin_sq_add_cos_sq (Real.pi / 1152 * 240)
  have e1 : sn 560 = Real.sin (Real.pi / 1152 * 320 + Real.pi / 1152 * 240) := by rw [sn]; congr 1; push_cast; ring
  have e2 : sn 80 = Real.sin (Real.pi / 1152 * 320 - Real.pi / 1152 * 240) := by rw [sn]; congr 1; push_cast; ring
  have e3 : sn 320 = Real.sin (Real.pi / 1152 * 320) := by rw [sn]; push_cast; rfl
  have e4 : sn 240 = Real.sin (Real.pi / 1152 * 240) := by rw [sn]; push_cast; rfl
  rw [e1, e2, e3, e4, Real.sin_add, Real.sin_sub]; linear_combination (Real.sin (Real.pi / 1152 * 240)) ^ 2 * a - (Real.sin (Real.pi / 1152 * 320)) ^ 2 * b

/-- If no relation is broken at the angle `y` and the sign, a copy of `K` lies in the hexagon (Lemma 1). -/
lemma fit {K : Set ℂ} (hK : IsCompact K) (θ : ℝ) (y : ℕ) (f : Bool) {h : ℕ → ℝ} (hh : ∀ n : ℕ, h n = supp K (e (θ + Real.pi / 1152 * n)))
    (O : ∀ i < 6, ¬ Broken h y f i) : ∃ G : ℂ ≃ᵢ ℂ, G '' K ⊆ hex := by
  have A0 : 0 < sn 560 := sn_pos (by norm_num) (by norm_num)
  have B0 : 0 < sn 240 := sn_pos (by norm_num) (by norm_num)
  have C0 : 0 < sn 320 := sn_pos (by norm_num) (by norm_num)
  set X := θ + Real.pi / 1152 * y with hX
  have half : ∀ n : ℕ, h (n + 1152) = supp K (e (θ + Real.pi / 1152 * n + Real.pi)) := fun n ↦ by rw [hh]; congr 2; push_cast; ring
  -- the angles of the second side and of the cuts
  have back : ∀ (u v : ℕ) (_ : u + v = 2304), e (θ + Real.pi / 1152 * (y + u : ℕ)) = e (X - Real.pi / 1152 * v) := fun u v huv ↦ by
    have : (u : ℝ) = 2304 - v := by rw [eq_sub_iff_add_eq]; exact_mod_cast huv
    rw [← e_period (X - Real.pi / 1152 * v)]; congr 1; simp only [hX]; push_cast; rw [this]; ring
  have et : e (θ + Real.pi / 1152 * (turn₂ y f : ℕ)) = e (on f X (Real.pi / 1152 * 560)) := by
    cases f with
    | false => congr 1; simp only [turn₂, hX, on]; push_cast; ring
    | true => exact_mod_cast back 1744 560 (by norm_num)
  have ep : e (θ + Real.pi / 1152 * (turn₃ y f : ℕ)) = e (on f X (Real.pi / 1152 * 320)) := by
    cases f with
    | false => congr 1; simp only [turn₃, hX, on]; push_cast; ring
    | true => exact_mod_cast back 1984 320 (by norm_num)
  have er : e (θ + Real.pi / 1152 * (turn₄ y f : ℕ)) = e (on f X (Real.pi / 1152 * 240)) := by
    cases f with
    | false => congr 1; simp only [turn₄, hX, on]; push_cast; ring
    | true => exact_mod_cast back 2064 240 (by norm_num)
  have s560 : Real.sin (Real.pi / 1152 * 560) = sn 560 := by rw [sn]; push_cast; rfl
  have s320 : Real.sin (Real.pi / 1152 * 320) = sn 320 := by rw [sn]; push_cast; rfl
  have s240 : Real.sin (Real.pi / 1152 * 240) = sn 240 := by rw [sn]; push_cast; rfl
  have d1 : Real.sin (Real.pi / 1152 * 560 - Real.pi / 1152 * 320) = sn 240 := by rw [sn]; congr 1; push_cast; ring
  have d2 : Real.sin (Real.pi / 1152 * 560 - Real.pi / 1152 * 240) = sn 320 := by rw [sn]; congr 1; push_cast; ring
  have nz : Real.sin (Real.pi / 1152 * 560) ≠ 0 := by rw [s560]; exact A0.ne'
  have hp := cut_eq X f (b := Real.pi / 1152 * 320) nz
  have hr := cut_eq X f (b := Real.pi / 1152 * 240) nz
  rw [d1, s320, s560, ← ep, ← et] at hp; rw [d2, s240, s560, ← er, ← et] at hr
  have hs : Real.sin (θ + Real.pi / 1152 * (turn₂ y f : ℕ) - X) ≠ 0 := by
    cases f with
    | false => rw [show θ + Real.pi / 1152 * (turn₂ y false : ℕ) - X = Real.pi / 1152 * 560 by simp only [turn₂, hX]; push_cast; ring]; exact nz
    | true =>
      rw [show θ + Real.pi / 1152 * (turn₂ y true : ℕ) - X = 2 * Real.pi - Real.pi / 1152 * 560 by simp only [turn₂, hX]; push_cast; ring, Real.sin_two_pi_sub]
      exact neg_ne_zero.2 nz
  have R0 := not_lt.1 (O 0 (by norm_num)); have R1 := not_lt.1 (O 1 (by norm_num)); have R2 := not_lt.1 (O 2 (by norm_num))
  have R3 := not_lt.1 (O 3 (by norm_num)); have R4 := not_lt.1 (O 4 (by norm_num)); have R5 := not_lt.1 (O 5 (by norm_num))
  simp only [lhs, rhs] at R0 R1 R2 R3 R4 R5
  simp only [half, hh y, hh (turn₂ y f), hh (turn₃ y f), ← hX] at R0 R1 R2 R3 R4 R5
  have det : sn 320 / sn 560 * (sn 320 / sn 560) - sn 240 / sn 560 * (sn 240 / sn 560) = sn 80 / sn 560 := by
    have := sq_sines
    field_simp; linarith
  obtain ⟨v, hv⟩ := shift_five hK (w₁ := w₁) (w₂ := w₂) (c := cc) (d := dd) hs hp hr (div_pos C0 A0) (div_pos B0 A0) R0 R1
    (le_of_mul_le_mul_left (by
      have : ∀ P Q R : ℝ, sn 560 * (P + sn 240 / sn 560 * Q + sn 320 / sn 560 * R) = sn 560 * P + (sn 240 * Q + sn 320 * R) := fun P Q R ↦ by field_simp; ring
      rw [this]; linarith) A0)
    (le_of_mul_le_mul_left (by
      have : ∀ P Q R : ℝ, sn 560 * (P + sn 320 / sn 560 * Q + sn 240 / sn 560 * R) = sn 560 * P + (sn 320 * Q + sn 240 * R) := fun P Q R ↦ by field_simp; ring
      have k : ∀ P Q R : ℝ, sn 560 * (sn 320 / sn 560 * P + sn 240 / sn 560 * Q - R) = sn 320 * P + sn 240 * Q - sn 560 * R := fun P Q R ↦ by field_simp
      rw [this, k]; linarith) A0)
    (by
      rw [det]; refine le_of_mul_le_mul_left ?_ A0
      have : ∀ P Q R : ℝ, sn 560 * (sn 80 / sn 560 * P + sn 240 / sn 560 * Q + sn 320 / sn 560 * R) = sn 80 * P + sn 240 * Q + sn 320 * R := fun P Q R ↦ by field_simp
      have k : ∀ P Q : ℝ, sn 560 * (sn 320 / sn 560 * P - sn 240 / sn 560 * Q) = sn 320 * P - sn 240 * Q := fun P Q ↦ by field_simp
      rw [this, k]; linarith)
    (by
      rw [det]; refine le_of_mul_le_mul_left ?_ A0
      have : ∀ P Q R : ℝ, sn 560 * (sn 80 / sn 560 * P + sn 320 / sn 560 * Q + sn 240 / sn 560 * R) = sn 80 * P + sn 320 * Q + sn 240 * R := fun P Q R ↦ by field_simp
      have k : ∀ P Q R : ℝ, sn 560 * (sn 80 / sn 560 * P + sn 240 / sn 560 * Q - sn 320 / sn 560 * R) = sn 80 * P + sn 240 * Q - sn 320 * R := fun P Q R ↦ by field_simp
      rw [this, k]; linarith)
  obtain ⟨G, hG⟩ := exists_iso X f v
  refine ⟨G, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨a, b, c, d⟩ := hv z hz
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hG]; have : on f X 0 = X := by cases f <;> simp [on]
    rw [this]; exact a
  · rw [hG, ← et]; exact b
  · rw [hG, ← ep]; exact c
  · rw [hG, ← er]; exact d

/-- The first relation that is broken is the child. -/
lemma stopped_of_no_copy {K : Set ℂ} (hK : IsCompact K) (θ : ℝ) {h : ℕ → ℝ} (hh : ∀ n : ℕ, h n = supp K (e (θ + Real.pi / 1152 * n)))
    (no : ¬ ∃ G : ℂ ≃ᵢ ℂ, G '' K ⊆ hex) : Stopped h := by
  classical
  intro x f
  have ex : ∃ i, i < 6 ∧ Broken h x f i := by
    by_contra! H; exact no (fit hK θ x f hh H)
  exact ⟨Nat.find ex, (Nat.find_spec ex).1, (Nat.find_spec ex).2, fun i hi b ↦ Nat.find_min ex hi ⟨hi.trans (Nat.find_spec ex).1, b⟩⟩

/-! ### The four ends -/

/-- The half turn if `p`, and the mirror image if `q`. As h has the period 2304, the angle 2303 n stands for -n. -/
def move (h : ℕ → ℝ) (p q : Bool) (n : ℕ) : ℝ := h ((if q = true then 2303 * n else n) + if p = true then 1152 else 0)

variable {h : ℕ → ℝ}

lemma turn₂_mod (x : ℕ) (f : Bool) : turn₂ x f = x + if f = true then 1744 else 560 := by cases f <;> rfl
lemma turn₃_mod (x : ℕ) (f : Bool) : turn₃ x f = x + if f = true then 1984 else 320 := by cases f <;> rfl
lemma turn₄_mod (x : ℕ) (f : Bool) : turn₄ x f = x + if f = true then 2064 else 240 := by cases f <;> rfl

/-- A relation keeps its left side if h and the angles do. -/
lemma lhs_congr {g h : ℕ → ℝ} {y t p r y' t' p' r' : ℕ} (e1 : g y = h y') (e2 : g (y + 1152) = h (y' + 1152)) (e3 : g t = h t') (e4 : g (t + 1152) = h (t' + 1152))
    (e5 : g p = h p') (e6 : g (r + 1152) = h (r' + 1152)) : ∀ i, lhs g y t p r i = lhs h y' t' p' r' i
  | 0 => by simp only [lhs, e1, e2]
  | 1 => by simp only [lhs, e3, e4]
  | 2 => by simp only [lhs, e1, e3, e6]
  | 3 => by simp only [lhs, e1, e5, e6]
  | 4 => by simp only [lhs, e4, e5, e6]
  | _ + 5 => by simp only [lhs, e2, e4, e5]

/-- What a move does to a relation. -/
lemma broken_move (per : ∀ y, h (y + 2304) = h y) (p q f : Bool) (x i : ℕ) :
    Broken (move h p q) x f i ↔ Broken h ((if q = true then 2303 * x else x) + if p = true then 1152 else 0) (xor q f) i := by
  unfold Broken
  refine iff_of_eq (congrArg (rhs i < ·) (lhs_congr ?_ ?_ ?_ ?_ ?_ ?_ i))
  all_goals refine same per ?_
  all_goals try simp only [turn₂_mod, turn₃_mod, turn₄_mod]
  all_goals cases p <;> cases q <;> cases f <;> simp <;> omega

lemma facts_move (F : Facts h) (p q : Bool) : Facts (move h p q) := by
  have S := fun {a b : ℕ} (e : a % 2304 = b % 2304) ↦ same F.per e
  have z0 : move h p q 0 + move h p q 1152 = h 0 + h 1152 := by
    cases p <;> cases q <;> simp only [move]
    · rfl
    · exact congrArg₂ (· + ·) (S (by simp)) (S (by simp))
    · rw [add_comm]; exact congrArg₂ (· + ·) (S (by simp)) (S (by simp))
    · rw [add_comm]; exact congrArg₂ (· + ·) (S (by simp)) (S (by simp))
  refine ⟨fun y ↦ ?_, fun y ↦ F.nonneg _, fun y ↦ F.half _, fun y a b hab ↦ ?_, ?_, fun j ↦ ?_, ?_⟩
  · exact S (by cases p <;> cases q <;> simp <;> omega)
  · cases q with
    | false =>
      have k := F.conv (y + if p = true then 1152 else 0) a b hab
      simp only [move, Bool.false_eq_true, ite_false]
      rwa [show y + (if p = true then 1152 else 0) + a = y + a + if p = true then 1152 else 0 by ring, show y + a + (if p = true then 1152 else 0) + b = y + a + b + if p = true then 1152 else 0 by ring] at k
    | true =>
      have k := F.conv (2303 * (y + a + b) + if p = true then 1152 else 0) b a (by omega)
      simp only [move, ite_true]
      rw [S (show (2303 * (y + a + b) + (if p = true then 1152 else 0) + b) % 2304 = (2303 * (y + a) + if p = true then 1152 else 0) % 2304 by omega),
        S (show (2303 * (y + a + b) + (if p = true then 1152 else 0) + b + a) % 2304 = (2303 * y + if p = true then 1152 else 0) % 2304 by omega), add_comm b a] at k
      linarith
  · refine le_trans (le_of_eq ?_) F.sum
    let g : ℕ → ℝ := fun j ↦ h (16 * j)
    have gp : ∀ k, g (k + 144) = g k := fun k ↦ S (by omega)
    cases q with
    | false =>
      rw [← sum_shift g gp (if p = true then 72 else 0)]
      exact Finset.sum_congr rfl fun j _ ↦ S (by cases p <;> simp; omega)
    | true =>
      rw [← sum_shift g gp (if p = true then 73 else 1), ← Finset.sum_range_reflect]
      exact Finset.sum_congr rfl fun j hj ↦ by
        have := Finset.mem_range.1 hj
        exact S (by cases p <;> simp <;> omega)
  · rw [z0]
    cases q with
    | false =>
      refine (F.width (j + if p = true then 72 else 0)).trans (le_of_eq (congrArg₂ (· + ·) (S ?_) (S ?_))) <;> cases p <;> simp <;> omega
    | true =>
      refine (F.width (2303 * j + if p = true then 72 else 0)).trans (le_of_eq (congrArg₂ (· + ·) (S ?_) (S ?_))) <;> cases p <;> simp <;> omega
  · rw [z0]; exact F.first

lemma stopped_move (per : ∀ y, h (y + 2304) = h y) (H : Stopped h) (p q : Bool) : Stopped (move h p q) := by
  intro x f
  obtain ⟨k, hk, a, b⟩ := H ((if q = true then 2303 * x else x) + if p = true then 1152 else 0) (xor q f)
  exact ⟨k, hk, (broken_move per p q f x k).2 a, fun i hi c ↦ b i hi ((broken_move per p q f x i).1 c)⟩

/-- The first strip is not too narrow at the start. -/
lemma kept_start (F : Facts h) (f : Bool) : ¬ Broken h 0 f 0 := by
  have a := F.first
  have b : TwoCuts.w₁ ≤ w₁ := by unfold TwoCuts.w₁ w₁ TwoCuts.W1 W1; norm_num
  simp only [Broken, lhs, rhs, not_lt, zero_add]; linarith

/-- If the five paths of the start are closed, no h has all the facts. -/
theorem no_facts (H : ∀ m, 1 ≤ m → m < 6 → Closed m [⟨0, false, m⟩]) (F : Facts h) (S : Stopped h) : False := by
  classical
  have ex : ∃ i, ∃ p q, Broken (move h p q) 0 false i := by
    obtain ⟨k, _, a, _⟩ := S 0 false
    exact ⟨k, false, false, (broken_move F.per false false false 0 k).2 (by simpa using a)⟩
  obtain ⟨p, q, hb⟩ := Nat.find_spec ex
  have low : ∀ i < Nat.find ex, ∀ p q, ¬ Broken (move h p q) 0 false i := fun i hi p q b ↦ Nat.find_min ex hi ⟨p, q, b⟩
  set m := Nat.find ex
  have F' := facts_move F p q
  have S' := stopped_move F.per S p q
  have m1 : 1 ≤ m := by
    by_contra! z; have : m = 0 := by omega
    rw [this] at hb; exact kept_start F' false hb
  have m6 : m < 6 := by
    obtain ⟨k, hk, a, _⟩ := S' 0 false
    by_contra! z; exact low k (by omega) p q a
  have ends : Ends (move h p q) m := by
    intro i hi x f hx b
    rw [broken_move F.per] at b
    refine low i hi (xor p (decide (x % 2304 = 1152))) (xor q f) ((broken_move F.per _ _ false 0 i).2 ?_)
    rw [Bool.xor_false]
    unfold Broken at b ⊢
    refine b.trans_eq (lhs_congr ?_ ?_ ?_ ?_ ?_ ?_ i)
    all_goals refine same F.per ?_
    all_goals try simp only [turn₂_mod, turn₃_mod, turn₄_mod]
    all_goals rcases (by omega : x % 2304 = 0 ∨ x % 2304 = 1152) with c | c <;> cases p <;> cases q <;> cases f <;> simp [c] <;> omega
  refine H m m1 m6 _ F' S' ends fun s hs ↦ ?_
  rw [List.mem_singleton.1 hs]; exact ⟨hb, fun i hi ↦ low i hi p q⟩

/-- If the five paths of the start are closed, the hexagon is a cover. -/
theorem cover_of_closed (H : ∀ m, 1 ≤ m → m < 6 → Closed m [⟨0, false, m⟩]) : ConvexCover.IsConvexCover hex := by
  refine ⟨convex_hex, fun γ hγ ↦ ?_⟩
  obtain ⟨hc, h01, hv⟩ := hγ
  -- the curve is moved so that it passes through 0
  let δ : ℝ → ℂ := fun s ↦ γ s - γ 0
  have dc : ContinuousOn δ (Icc 0 1) := hc.sub continuousOn_const
  have d01 : δ 0 = δ 1 := by simp only [δ, h01]
  have dv : eVariationOn δ (Icc 0 1) ≤ 1 := by
    rw [← hv]; refine le_of_eq ?_; simp only [eVariationOn, δ, edist_sub_right]
  have d0 : δ 0 = 0 := sub_self _
  by_contra no
  obtain ⟨θ, F⟩ := facts_of_curve dc d01 dv d0
  refine no_facts H F (stopped_of_no_copy (isCompact_Icc.image_of_continuousOn dc) θ (fun _ ↦ rfl) ?_)
  rintro ⟨G, hG⟩
  refine no ⟨(IsometryEquiv.subRight (γ 0)).trans G, ?_⟩
  rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
  exact hG ⟨δ s, ⟨s, hs, rfl⟩, rfl⟩

end FiveCircuits
