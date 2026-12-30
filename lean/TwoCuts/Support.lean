module

public import SmallCover.Length

@[expose] public section

/-! What a leaf uses of the support function h of a closed curve of length 1: convexity in the angle, and 0 ≤ h ≤ 1/2 when the curve passes through 0. -/
open Set SmallCover
namespace TwoCuts

lemma dot_le_supp {K : Set ℂ} (hK : IsCompact K) {x : ℂ} (hx : x ∈ K) (v : ℂ) : dot v x ≤ supp K v :=
  le_csSup (hK.image (continuous_dot v)).bddAbove ⟨x, hx, rfl⟩
lemma supp_le {K : Set ℂ} (hne : K.Nonempty) {v : ℂ} {c : ℝ} (h : ∀ x ∈ K, dot v x ≤ c) : supp K v ≤ c :=
  csSup_le (hne.image _) (by rintro _ ⟨x, hx, rfl⟩; exact h x hx)

theorem supp_conv {K : Set ℂ} (hK : IsCompact K) (hne : K.Nonempty) {u v w : ℝ} (huv : u ≤ v) (hvw : v ≤ w) (h0 : u < w) (h : w - u < Real.pi) :
    supp K (e v) * Real.sin (w - u) ≤ supp K (e u) * Real.sin (w - v) + supp K (e w) * Real.sin (v - u) := by
  have hs : 0 < Real.sin (w - u) := Real.sin_pos_of_pos_of_lt_pi (by linarith) h
  have h1 : 0 ≤ Real.sin (w - v) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have h2 : 0 ≤ Real.sin (v - u) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  rw [← le_div_iff₀ hs]
  refine supp_le hne fun x hx ↦ ?_
  rw [le_div_iff₀ hs]
  have a := mul_le_mul_of_nonneg_right (dot_le_supp hK hx (e u)) h1
  have b := mul_le_mul_of_nonneg_right (dot_le_supp hK hx (e w)) h2
  refine le_trans (le_of_eq ?_) (add_le_add a b)
  have s := Real.sin_sq_add_cos_sq v
  have e1 : Real.cos v * Real.sin (w - u) = Real.cos u * Real.sin (w - v) + Real.cos w * Real.sin (v - u) := by simp only [Real.sin_sub]; ring
  have e2 : Real.sin v * Real.sin (w - u) = Real.sin u * Real.sin (w - v) + Real.sin w * Real.sin (v - u) := by simp only [Real.sin_sub]; ring
  simp only [dot, e]; linear_combination x.re * e1 + x.im * e2

lemma var_split' (f : ℝ → ℂ) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) : eVariationOn f (Icc a c) = eVariationOn f (Icc a b) + eVariationOn f (Icc b c) := by
  have := eVariationOn.Icc_add_Icc f (s := univ) hab hbc (mem_univ b)
  simpa using this.symm

/-- Two points of a closed curve of length at most 1 are at most 1/2 apart. -/
lemma dist_half {γ : ℝ → ℂ} (h01 : γ 0 = γ 1) (hv : eVariationOn γ (Icc 0 1) ≤ 1) {s t : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) : dist (γ s) (γ t) ≤ 1 / 2 := by
  wlog hst : s ≤ t generalizing s t
  · rw [dist_comm]; exact this ht hs (le_of_not_ge hst)
  have a : edist (γ 0) (γ s) ≤ eVariationOn γ (Icc 0 s) := eVariationOn.edist_le _ (left_mem_Icc.2 hs.1) (right_mem_Icc.2 hs.1)
  have b : edist (γ s) (γ t) ≤ eVariationOn γ (Icc s t) := eVariationOn.edist_le _ (left_mem_Icc.2 hst) (right_mem_Icc.2 hst)
  have c : edist (γ t) (γ 1) ≤ eVariationOn γ (Icc t 1) := eVariationOn.edist_le _ (left_mem_Icc.2 ht.2) (right_mem_Icc.2 ht.2)
  have s1 := var_split' γ hs.1 (hst.trans ht.2)
  have s2 := var_split' γ hst ht.2
  have : edist (γ 0) (γ s) + (edist (γ s) (γ t) + edist (γ t) (γ 1)) ≤ 1 := by
    refine le_trans (add_le_add a (add_le_add b c)) ?_
    rw [← s2, ← s1]; exact hv
  simp only [edist_dist] at this
  rw [← ENNReal.ofReal_add dist_nonneg dist_nonneg, ← ENNReal.ofReal_add dist_nonneg (by positivity), ENNReal.ofReal_le_one] at this
  have tri := dist_triangle (γ s) (γ 0) (γ t)
  rw [dist_comm (γ s) (γ 0), h01, dist_comm (γ 1) (γ t)] at tri
  rw [h01] at this; linarith

theorem supp_half {γ : ℝ → ℂ} (hc : ContinuousOn γ (Icc 0 1)) (h01 : γ 0 = γ 1) (hv : eVariationOn γ (Icc 0 1) ≤ 1) (h0 : γ 0 = 0) (s : ℝ) :
    0 ≤ supp (γ '' Icc 0 1) (e s) ∧ supp (γ '' Icc 0 1) (e s) ≤ 1 / 2 := by
  have m : (0:ℂ) ∈ γ '' Icc 0 1 := ⟨0, by simp, h0⟩
  constructor
  · have := dot_le_supp (isCompact_Icc.image_of_continuousOn hc) m (e s); simpa [dot] using this
  · refine supp_le ⟨0, m⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    have d := dist_half h01 hv ht (show (0:ℝ) ∈ Icc (0:ℝ) 1 by simp)
    rw [h0, dist_zero_right] at d
    have n : ‖e s‖ = 1 := by rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_apply]; simp only [e]; nlinarith [Real.sin_sq_add_cos_sq s]
    exact (dot_le _ _).trans (by rw [n]; linarith)

end TwoCuts
