module

public import ConvexCover.Placement
public import ConvexCover.Walk
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

@[expose] public section

/-! From the starting box to every convex cover. -/

open MeasureTheory Set
open scoped Pointwise

namespace ConvexCover

/-- The starting box. -/
def root : Bx := ⟨151552, 151552, 0, 0, 0, 151552, 151552, 352256, 352256, 1048576⟩

/-! ### Far placements -/

lemma disc_mem {T : Set ℂ} (hT : Metric.closedBall 0 (1048576 / (2 * Real.pi)) ⊆ T) {i : ℕ} (hi : i < 96) :
    (⟨px i, py i⟩ : ℂ) ∈ T := by
  apply hT
  rw [mem_closedBall_zero_iff]
  have h1 : (166886 : ℝ) ≤ 1048576 / (2 * Real.pi) := by
    rw [le_div_iff₀ (by positivity)]; linarith [Real.pi_lt_d6]
  refine le_trans ?_ h1
  have h2 := table_in i hi
  have h3 : (px i : ℝ) * px i + py i * py i ≤ 166886 * 166886 := by exact_mod_cast h2
  rw [Complex.norm_def, Complex.normSq_mk]
  exact Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩

/-- The list of a far point on the positive x axis and half the disc. -/
noncomputable def farList (s : ℝ) (m : ℕ) : ℂ := if m = 0 ∨ m = 50 then s else ⟨px (23 + m), py (23 + m)⟩

lemma half_sum : ∑ m ∈ Finset.range 48, (part (23 + (m + 1) + 1) - part (23 + (m + 1))) = 87433179064 := by decide +kernel

lemma p24 : px 24 = 0 ∧ py 24 = 166886 := by decide +kernel
lemma p72 : px 72 = 0 ∧ py 72 = -166886 := by decide +kernel

attribute [local irreducible] px py part

lemma far_real {T : Set ℂ} (hc : Convex ℝ T) (hT : Metric.closedBall 0 (1048576 / (2 * Real.pi)) ⊆ T) {s : ℝ}
    (hs : 399521 ≤ s) (hm : (s : ℂ) ∈ T) : ENNReal.ofReal (0.1004 * 1099511627776) < volume T := by
  have f0 : farList s 0 = s := by simp [farList]
  have f50 : farList s 50 = s := by simp [farList]
  have fm : ∀ m, 0 < m → m < 50 → farList s m = ⟨px (23 + m), py (23 + m)⟩ := fun m h h' ↦ by
    unfold farList; rw [ite_eq_right (by omega)]
  have c0 : cr (farList s 0) (farList s 1) = 166886 * s := by
    rw [f0, fm 1 (by omega) (by omega)]; simp [cr, p24.2]; ring
  have c49 : cr (farList s 49) (farList s 50) = 166886 * s := by
    rw [f50, fm 49 (by omega) (by omega)]; simp [cr, p72.2]
  have cm : ∀ m, 0 < m → m < 49 → cr (farList s m) (farList s (m + 1)) = ((part (23 + m + 1) - part (23 + m) : ℤ) : ℝ) := by
    intro m h h'
    rw [fm m h (by omega), fm (m + 1) (by omega) (by omega)]
    have := (table_step (23 + m) (by omega)).2
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    rw [← this]; simp only [cr]; push_cast; rfl
  have hpos : ∀ m < 50, 0 < cr (farList s m) (farList s (m + 1)) := by
    intro m h
    rcases Nat.eq_zero_or_pos m with rfl | h0
    · rw [c0]; positivity
    rcases Nat.lt_or_ge m 49 with h1 | h1
    · rw [cm m h0 h1]; exact_mod_cast (table_step (23 + m) (by omega)).1
    · obtain rfl : m = 49 := by omega
      rw [c49]; positivity
  have hsum : ∑ m ∈ Finset.range 50, cr (farList s m) (farList s (m + 1)) = 166886 * s + 87433179064 + 166886 * s := by
    rw [Finset.sum_range_succ, c49, Finset.sum_range_succ', c0]
    have : ∑ m ∈ Finset.range 48, cr (farList s (m + 1)) (farList s (m + 1 + 1)) = 87433179064 := by
      rw [Finset.sum_congr rfl fun m hm ↦ cm (m + 1) (by omega) (by have := Finset.mem_range.1 hm; omega), ← Int.cast_sum, half_sum]
      norm_num
    rw [this]; ring
  have hups : ups (farList s) 50 ≤ 1 := by
    unfold ups
    calc _ ≤ ∑ m ∈ Finset.range 50, if m = 49 then 1 else 0 := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          have hm := Finset.mem_range.1 hm
          split_ifs with h1 h2 h2
          · exact le_rfl
          · exfalso
            obtain ⟨h1, h3⟩ := h1
            rcases Nat.eq_zero_or_pos m with rfl | h0
            · rw [f0] at h1; simp at h1
            rw [fm m h0 hm] at h1; rw [fm (m + 1) (by omega) (by omega)] at h3
            have a1 : py (23 + m) < 0 := by simpa using h1
            have a2 : ¬ py (23 + (m + 1)) < 0 := by push Not; simpa using h3
            rw [table_below _ (by omega)] at a1 a2; omega
          · exact zero_le_one
          · exact le_rfl
      _ = 1 := by simp
  have hmem : ∀ m ≤ 50, farList s m ∈ T := by
    intro m hm'
    by_cases h : m = 0 ∨ m = 50
    · rcases h with h | h <;> subst h
      · rw [f0]; exact hm
      · rw [f50]; exact hm
    · rw [fm m (by omega) (by omega)]; exact disc_mem hT (by omega)
  have hturn : turned (farList s) 50 ≤ 2 * Real.pi := by
    rw [turned_eq hpos (f50.trans f0.symm)]
    have h1 : (ups (farList s) 50 : ℝ) ≤ 1 := by exact_mod_cast hups
    exact (mul_le_mul_of_nonneg_right h1 Real.two_pi_pos.le).trans_eq (one_mul _)
  have hzero : (0 : ℂ) ∈ T := hT (Metric.mem_closedBall_self (by positivity))
  have ha := area_le hc hzero hmem hpos hturn
  refine lt_of_lt_of_le ?_ ha
  rw [hsum]
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)

lemma far {T : Set ℂ} (hc : Convex ℝ T) (hT : Metric.closedBall 0 (1048576 / (2 * Real.pi)) ⊆ T) {w : ℂ} (hw : w ∈ T)
    (h : 399521 ^ 2 ≤ w.re ^ 2 + w.im ^ 2) : ENNReal.ofReal (0.1004 * 1099511627776) < volume T := by
  have hn : 399521 ≤ ‖w‖ := by
    rw [Complex.norm_def, Complex.normSq_apply]; exact Real.le_sqrt_of_sq_le (by linarith)
  have h0 : (‖w‖ : ℂ) ≠ 0 := by
    have : ‖w‖ ≠ 0 := by linarith
    exact_mod_cast this
  set L : ℂ ≃ₗᵢ[ℝ] ℂ := rotation ⟨w / ‖w‖, by
    simp only [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk, mem_sphere_iff_norm, sub_zero, norm_div, Complex.norm_real, norm_norm]
    exact div_self (by linarith)⟩
  have eL : ∀ z, L z = w / ‖w‖ * z := fun z ↦ rfl
  rw [← volume_preimage L]
  refine far_real (convex_preimage L hc) (ball_preimage L hT) hn ?_
  rw [mem_preimage, eL, div_mul_cancel₀ _ h0]; exact hw

/-! ### The whole -/

lemma corner_item {i : ℕ} (hi : ¬ i < 98) : ∃ e f : ℝ, (e = 1 ∨ e = -1) ∧ (f = 1 ∨ f = -1) ∧ (px i : ℝ) = e * 90544 ∧ (py i : ℝ) = f * 171600 := by
  have h1 : ¬ i < 96 := by omega
  have h2 : ¬ i = 96 := by omega
  have h3 : ¬ i = 97 := by omega
  refine ⟨if i = 98 ∨ i = 101 then 1 else -1, if i < 100 then 1 else -1, by split_ifs <;> simp, by split_ifs <;> simp, ?_, ?_⟩
  · simp only [px, h1, h2, h3, ite_false, beq_iff_eq, Bool.or_eq_true]; split_ifs <;> norm_num
  · simp only [py, h1, hi, ite_false]; split_ifs <;> norm_num

/-- If the bound holds over the starting box, it holds for every convex cover. -/
theorem area_gt_of_root (h : Covered root) (S : Set ℂ) (hS : IsConvexCover S) : ENNReal.ofReal 0.1004 < volume S := by
  obtain ⟨S', m, t, c, hp, hv, m1, m2, hc, hr⟩ := exists_placed hS
  rw [← hv]
  set T : Set ℂ := (1048576 : ℝ) • S' with hTdef
  have memT : ∀ z : ℂ, z ∈ S' → (1048576 : ℂ) * z ∈ T := fun z hz ↦ ⟨z, hz, by simp⟩
  have volT : volume T = ENNReal.ofReal 1099511627776 * volume S' := by
    rw [hTdef, Measure.addHaar_smul, Complex.finrank_real_complex]; norm_num
  suffices hT : ENNReal.ofReal (0.1004 * 1099511627776) < volume T by
    rw [volT, mul_comm, ENNReal.ofReal_mul (by norm_num)] at hT
    exact (ENNReal.mul_lt_mul_iff_right (by simp) ENNReal.ofReal_ne_top).1 hT
  have convT : Convex ℝ T := hp.convex.smul _
  have ballT : Metric.closedBall 0 (1048576 / (2 * Real.pi)) ⊆ T := by
    intro z hz
    refine ⟨z / 1048576, hp.disc ?_, ?_⟩
    · rw [mem_closedBall_zero_iff] at hz ⊢
      rw [norm_div, show ‖(1048576 : ℂ)‖ = 1048576 by simp, div_le_iff₀ (by norm_num)]
      refine hz.trans_eq ?_; ring
    · simp only [Complex.real_smul]; push_cast; field_simp
  have rectT : ∀ e f : ℝ, (e = 1 ∨ e = -1) → (f = 1 ∨ f = -1) → (1048576 : ℂ) * (t + c * corner e f) ∈ T :=
    fun e f he hf ↦ memT _ (hp.rect e f he hf)
  have hn : c.re ^ 2 + c.im ^ 2 = 1 := by
    have : Complex.normSq c = 1 := by rw [Complex.normSq_eq_norm_sq, hc]; norm_num
    rw [Complex.normSq_apply] at this; linarith
  -- far placements
  by_cases f1 : 303104 ^ 2 ≤ (1048576 * m.re) ^ 2 + (1048576 * m.im) ^ 2
  · refine far convT ballT (memT _ hp.right) ?_
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im]; norm_num; nlinarith
  by_cases f2 : 352256 ^ 2 ≤ (1048576 * t.re) ^ 2 + (1048576 * t.im) ^ 2
  · have key : ∀ e f : ℝ, (e = 1 ∨ e = -1) → (f = 1 ∨ f = -1) → 0 ≤ t.re * (c * corner e f).re + t.im * (c * corner e f).im →
        ENNReal.ofReal (0.1004 * 1099511627776) < volume T := by
      intro e f he hf h0
      refine far convT ballT (rectT e f he hf) ?_
      have hq : (c * corner e f).re ^ 2 + (c * corner e f).im ^ 2 = (90544 / 1048576) ^ 2 + (171600 / 1048576) ^ 2 := by
        have he2 : e ^ 2 = 1 := by rcases he with rfl | rfl <;> norm_num
        have hf2 : f ^ 2 = 1 := by rcases hf with rfl | rfl <;> norm_num
        simp only [Complex.mul_re, Complex.mul_im, corner]
        linear_combination ((e * (90544 / 1048576)) ^ 2 + (f * (171600 / 1048576)) ^ 2) * hn + (90544 / 1048576) ^ 2 * he2 + (171600 / 1048576) ^ 2 * hf2
      generalize c * corner e f = v at *
      simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im]; norm_num; norm_num at hq f2; nlinarith
    rcases le_total 0 (t.re * (c * corner 1 1).re + t.im * (c * corner 1 1).im) with h0 | h0
    · exact key 1 1 (Or.inl rfl) (Or.inl rfl) h0
    · refine key (-1) (-1) (Or.inr rfl) (Or.inr rfl) ?_
      rw [← neg_corner 1 1, mul_neg, Complex.neg_re, Complex.neg_im]; linarith
  -- the starting box
  push Not at f1 f2
  have hr1 : 0 < 1 + c.re := by linarith
  set u := c.im / (1 + c.re) with hu
  have u1 : u ^ 2 ≤ 1 := by
    rw [hu, div_pow, div_le_one (by positivity)]; nlinarith
  have hD : 0 < 1 + u ^ 2 := by positivity
  have hD' : 1 + u ^ 2 = 2 / (1 + c.re) := by
    rw [hu]; field_simp; linear_combination hn
  have hcr : c.re = (1 - u ^ 2) / (1 + u ^ 2) := by
    rw [eq_div_iff hD.ne', show 1 - u ^ 2 = 2 - (1 + u ^ 2) by ring, hD']; field_simp; ring
  have hci : c.im = 2 * u / (1 + u ^ 2) := by
    rw [hD', hu]; field_simp
  have u2 := abs_le.1 (abs_le_one_iff_mul_self_le_one.2 (by linarith [u1, sq u] : u * u ≤ 1))
  have x1 := abs_lt.1 (abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg (1048576 * m.im)] : (1048576 * m.re) ^ 2 < 303104 ^ 2) (by norm_num))
  have x2 := abs_lt.1 (abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg (1048576 * m.re)] : (1048576 * m.im) ^ 2 < 303104 ^ 2) (by norm_num))
  have x3 := abs_lt.1 (abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg (1048576 * t.im)] : (1048576 * t.re) ^ 2 < 352256 ^ 2) (by norm_num))
  have x4 := abs_lt.1 (abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg (1048576 * t.re)] : (1048576 * t.im) ^ 2 < 352256 ^ 2) (by norm_num))
  let z : Z := ![1048576 * m.re, 1048576 * m.im, 1048576 * t.re, 1048576 * t.im, 1048576 * u]
  refine h z ?_ T ⟨convT, ballT (Metric.mem_closedBall_self (by positivity)), fun i ↦ ?_⟩
  · have k : ∀ x c h : ℝ, c - h ≤ x → x ≤ c + h → |x - c| ≤ h := fun x c h h1 h2 ↦ abs_le.2 ⟨by linarith, by linarith⟩
    refine ⟨k _ _ _ ?_ ?_, k _ _ _ ?_ ?_, k _ _ _ ?_ ?_, k _ _ _ ?_ ?_, k _ _ _ ?_ ?_⟩ <;> simp [z, root] <;> linarith
  · by_cases hi : i < 96
    · rw [pt_disc hi]; exact disc_mem ballT hi
    by_cases hi' : i < 98
    · obtain rfl | rfl : i = 96 ∨ i = 97 := by omega
      · convert memT _ hp.right using 1
        apply Complex.ext <;> simp [pt, px, py, sg, z]; ring
      · convert memT _ hp.left using 1
        apply Complex.ext <;> simp [pt, px, py, sg, z]; ring
    · obtain ⟨e, f, he, hf, h1, h2⟩ := corner_item hi'
      convert rectT e f he hf using 1
      have hd : (1099511627776 + (1048576 * u) ^ 2 : ℝ) = 1099511627776 * (1 + u ^ 2) := by ring
      apply Complex.ext
      · simp only [pt, hi', ite_false, h1, h2, den, z, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, corner, hcr, hci]
        simp; rw [hd]; field_simp; ring
      · simp only [pt, hi', ite_false, h1, h2, den, z, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, corner, hcr, hci]
        simp; rw [hd]; field_simp; ring

end ConvexCover
