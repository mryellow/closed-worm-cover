module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Tactic

@[expose] public section

/-! Closed curves of length exactly 1: the circle, and closed polygons of perimeter 1. -/

open Set Filter Topology
open scoped ENNReal NNReal

namespace ConvexCover

/-- `γ`, on `[0, 1]`, is a curve from `z` to `w` of length `L`. -/
def Piece (γ : ℝ → ℂ) (z w : ℂ) (L : ℝ≥0∞) : Prop :=
  ContinuousOn γ (Icc 0 1) ∧ γ 0 = z ∧ γ 1 = w ∧ eVariationOn γ (Icc 0 1) = L

lemma var_le_of_lipschitz {f : ℝ → ℂ} {C : ℝ≥0} (h : LipschitzWith C f) : eVariationOn f (Icc 0 1) ≤ C := by
  have := (h.lipschitzOnWith (s := univ)).comp_eVariationOn_le (g := id) (s := Icc (0 : ℝ) 1) (mapsTo_univ _ _)
  simpa [eVariationOn_id_Icc] using this

lemma exists_segment (z w : ℂ) : ∃ γ, Piece γ z w (edist z w) := by
  refine ⟨fun t ↦ z + t * (w - z), by fun_prop, by simp, by simp, le_antisymm ?_ ?_⟩
  · have : LipschitzWith ‖w - z‖₊ (fun t : ℝ ↦ z + t * (w - z)) := by
      refine LipschitzWith.of_dist_le_mul fun s t ↦ ?_
      have e : z + s * (w - z) - (z + t * (w - z)) = ((s - t : ℝ) : ℂ) * (w - z) := by push_cast; ring
      rw [dist_eq_norm, e, norm_mul, Complex.norm_real, mul_comm]; rfl
    refine (var_le_of_lipschitz this).trans_eq ?_
    rw [edist_comm, edist_eq_enorm_sub]; rfl
  · have := eVariationOn.edist_le (fun t : ℝ ↦ z + t * (w - z)) (s := Icc 0 1) (x := 0) (y := 1) (by simp) (by simp)
    simpa using this

lemma Piece.concat {γ₁ γ₂ : ℝ → ℂ} {z w v : ℂ} {L M : ℝ≥0∞} (h₁ : Piece γ₁ z w L) (h₂ : Piece γ₂ w v M) :
    ∃ γ, Piece γ z v (L + M) ∧ γ₁ '' Icc 0 1 ⊆ γ '' Icc 0 1 ∧ γ₂ '' Icc 0 1 ⊆ γ '' Icc 0 1 := by
  obtain ⟨c₁, a₁, b₁, l₁⟩ := h₁; obtain ⟨c₂, a₂, b₂, l₂⟩ := h₂
  set γ : ℝ → ℂ := fun t ↦ if t ≤ 1 / 2 then γ₁ (2 * t) else γ₂ (2 * t - 1) with hγ
  have e₁ : EqOn γ (γ₁ ∘ fun t ↦ 2 * t) (Icc 0 (1 / 2)) := fun t ht ↦ by simp only [hγ, ite_eq_left ht.2, Function.comp]
  have e₂ : EqOn γ (γ₂ ∘ fun t ↦ 2 * t - 1) (Icc (1 / 2) 1) := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with h | h
    · subst h; simp [hγ, a₂, b₁]
    · simp only [hγ, ite_eq_right (not_le.2 h), Function.comp]
  have i₁ : (fun t : ℝ ↦ 2 * t) '' Icc 0 (1 / 2) = Icc 0 1 := by
    rw [Set.image_mul_left_Icc (by norm_num) (by norm_num)]; norm_num
  have i₂ : (fun t : ℝ ↦ 2 * t - 1) '' Icc (1 / 2) 1 = Icc 0 1 := by
    ext x; constructor
    · rintro ⟨t, ⟨h, h'⟩, rfl⟩; constructor <;> simp only <;> linarith
    · rintro ⟨h, h'⟩; exact ⟨(x + 1) / 2, ⟨by linarith, by linarith⟩, by ring⟩
  have u : Icc (0 : ℝ) (1 / 2) ∪ Icc (1 / 2) 1 = Icc 0 1 := Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)
  have k₁ : ContinuousOn γ (Icc 0 (1 / 2)) :=
    (c₁.comp (by fun_prop) (by rw [← i₁]; exact mapsTo_image _ _)).congr e₁
  have k₂ : ContinuousOn γ (Icc (1 / 2) 1) :=
    (c₂.comp (by fun_prop) (by rw [← i₂]; exact mapsTo_image _ _)).congr e₂
  have m₁ : MonotoneOn (fun t : ℝ ↦ 2 * t) (Icc 0 (1 / 2)) := fun _ _ _ _ h ↦ by simp only; linarith
  have m₂ : MonotoneOn (fun t : ℝ ↦ 2 * t - 1) (Icc (1 / 2) 1) := fun _ _ _ _ h ↦ by simp only; linarith
  refine ⟨γ, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [← u]; exact k₁.union_of_isClosed k₂ isClosed_Icc isClosed_Icc
  · simp [hγ, a₁]
  · have := e₂ (x := 1) (by norm_num); simp only [Function.comp] at this; rw [this, ← b₂]; norm_num
  · have := eVariationOn.Icc_add_Icc γ (s := univ) (a := 0) (b := 1 / 2) (c := 1) (by norm_num) (by norm_num) (mem_univ _)
    simp only [univ_inter] at this
    rw [← this, eVariationOn.congr e₁, eVariationOn.congr e₂, eVariationOn.comp_eq_of_monotoneOn _ _ m₁,
      eVariationOn.comp_eq_of_monotoneOn _ _ m₂, i₁, i₂, l₁, l₂]
  · have : γ₁ '' Icc 0 1 = γ '' Icc 0 (1 / 2) := by rw [e₁.image_eq, image_comp, i₁]
    rw [this, ← u]; exact image_mono subset_union_left
  · have : γ₂ '' Icc 0 1 = γ '' Icc (1 / 2) 1 := by rw [e₂.image_eq, image_comp, i₂]
    rw [this, ← u]; exact image_mono subset_union_right

lemma Piece.left_mem {γ : ℝ → ℂ} {z w : ℂ} {L : ℝ≥0∞} (h : Piece γ z w L) : z ∈ γ '' Icc 0 1 := ⟨0, by simp, h.2.1⟩
lemma Piece.right_mem {γ : ℝ → ℂ} {z w : ℂ} {L : ℝ≥0∞} (h : Piece γ z w L) : w ∈ γ '' Icc 0 1 := ⟨1, by simp, h.2.2.1⟩

/-- A segment, there and back. -/
lemma exists_twice (z w : ℂ) : ∃ γ, Piece γ z z (edist z w + edist w z) ∧ {z, w} ⊆ γ '' Icc 0 1 := by
  obtain ⟨γ₁, h₁⟩ := exists_segment z w; obtain ⟨γ₂, h₂⟩ := exists_segment w z
  obtain ⟨γ, h, s₁, s₂⟩ := h₁.concat h₂
  exact ⟨γ, h, by rintro _ (rfl | rfl); exacts [h.left_mem, s₁ h₁.right_mem]⟩

/-- A closed polygon with four corners. -/
lemma exists_quad (a b c d : ℂ) : ∃ γ, Piece γ a a ((edist a b + edist b c) + (edist c d + edist d a)) ∧
    {a, b, c, d} ⊆ γ '' Icc 0 1 := by
  obtain ⟨γ₁, h₁⟩ := exists_segment a b; obtain ⟨γ₂, h₂⟩ := exists_segment b c
  obtain ⟨γ₃, h₃⟩ := exists_segment c d; obtain ⟨γ₄, h₄⟩ := exists_segment d a
  obtain ⟨δ₁, k₁, s₁, s₂⟩ := h₁.concat h₂; obtain ⟨δ₂, k₂, s₃, s₄⟩ := h₃.concat h₄
  obtain ⟨γ, h, t₁, t₂⟩ := k₁.concat k₂
  refine ⟨γ, h, ?_⟩
  rintro _ (rfl | rfl | rfl | rfl)
  exacts [h.left_mem, t₁ (s₁ h₁.right_mem), t₁ k₁.right_mem, t₂ (s₃ h₃.right_mem)]

/-- The circle of length 1 about 0. -/
noncomputable def circle (t : ℝ) : ℂ := (1 / (2 * Real.pi) : ℝ) * Complex.exp (Complex.I * (2 * Real.pi * t : ℝ))

lemma dist_circle (s t : ℝ) : dist (circle s) (circle t) = 1 / Real.pi * |Real.sin (Real.pi * (s - t))| := by
  have hpi := Real.pi_pos
  have e : circle s - circle t = (1 / (2 * Real.pi) : ℝ) * (Complex.exp (Complex.I * (2 * Real.pi * t : ℝ)) *
      (Complex.exp (Complex.I * (2 * Real.pi * (s - t) : ℝ)) - 1)) := by
    unfold circle; rw [mul_sub, ← Complex.exp_add]; push_cast; ring_nf
  have n1 : ‖Complex.exp (Complex.I * (2 * Real.pi * t : ℝ))‖ = 1 := by
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
  rw [dist_eq_norm, e, norm_mul, norm_mul, n1, Complex.norm_exp_I_mul_ofReal_sub_one, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), Real.norm_eq_abs, abs_mul, abs_of_pos two_pos,
    show 2 * Real.pi * (s - t) / 2 = Real.pi * (s - t) by ring]
  field_simp

lemma circle_lipschitz : LipschitzWith 1 circle := by
  refine LipschitzWith.of_dist_le_mul fun s t ↦ ?_
  have hpi := Real.pi_pos
  rw [dist_circle, Real.dist_eq, NNReal.coe_one, one_mul]
  have : |Real.sin (Real.pi * (s - t))| ≤ Real.pi * |s - t| := by
    refine (Real.abs_sin_le_abs).trans_eq ?_; rw [abs_mul, abs_of_pos hpi]
  calc _ ≤ 1 / Real.pi * (Real.pi * |s - t|) := by gcongr
    _ = |s - t| := by field_simp

lemma circle_piece : Piece circle (circle 0) (circle 0) 1 := by
  have hpi := Real.pi_pos
  refine ⟨circle_lipschitz.continuous.continuousOn, rfl, ?_, le_antisymm ?_ ?_⟩
  · have := dist_circle 1 0; simpa [Real.sin_pi] using this
  · simpa using var_le_of_lipschitz circle_lipschitz
  · have key : ∀ n : ℕ, ENNReal.ofReal (1 - 3 / ((n : ℝ) + 4)) ≤ eVariationOn circle (Icc 0 1) := by
      intro n
      have hN : (0 : ℝ) < (n : ℝ) + 4 := by positivity
      have h := eVariationOn.sum_le_of_monotoneOn_Iic (f := circle) (s := Icc 0 1) (n := n + 4)
        (u := fun i ↦ (i : ℝ) / ((n : ℝ) + 4)) (fun i _ j _ hij ↦ by simp only; gcongr) (fun i hi ↦ by
          refine ⟨by positivity, (div_le_one hN).2 ?_⟩; exact_mod_cast hi)
      refine le_trans ?_ h
      have hs : ∀ i ∈ Finset.range (n + 4), edist (circle (((i + 1 : ℕ) : ℝ) / ((n : ℝ) + 4))) (circle ((i : ℝ) / ((n : ℝ) + 4))) =
          ENNReal.ofReal (1 / Real.pi * |Real.sin (Real.pi / ((n : ℝ) + 4))|) := by
        intro i _
        rw [edist_dist, dist_circle]; congr 4; push_cast; field_simp; ring
      rw [Finset.sum_congr rfl hs, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      set x := Real.pi / ((n : ℝ) + 4) with hx
      have x0 : 0 < x := by positivity
      have hp4 := Real.pi_le_four
      have x1 : x ≤ 1 := by rw [hx, div_le_one hN]; have : (0 : ℝ) ≤ n := by positivity
                            linarith
      have hsin := Real.sin_gt_sub_cube x0
      have e : (((n + 4 : ℕ) : ℝ)) = Real.pi / x := by rw [hx]; push_cast; field_simp
      have e3 : 3 / ((n : ℝ) + 4) = 3 / Real.pi * x := by rw [hx]; field_simp
      rw [e, e3]
      have : Real.sin x ≤ |Real.sin x| := le_abs_self _
      have h1 : 1 - x ^ 2 / 4 ≤ Real.pi / x * (1 / Real.pi * |Real.sin x|) := by
        have : Real.pi / x * (1 / Real.pi * |Real.sin x|) = |Real.sin x| / x := by field_simp
        rw [this, le_div_iff₀ x0]; nlinarith [pow_pos x0 3]
      have h2 : x ^ 2 / 4 ≤ 3 / Real.pi * x := by
        have : 3 / 4 ≤ 3 / Real.pi := by gcongr
        nlinarith
      linarith
    have lim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 - 3 / ((n : ℝ) + 4))) atTop (𝓝 1) := by
      have h0 : Tendsto (fun n : ℕ ↦ (n : ℝ) + 4) atTop atTop :=
        tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
      have : Tendsto (fun n : ℕ ↦ 1 - 3 / ((n : ℝ) + 4)) atTop (𝓝 (1 - 0)) := (h0.const_div_atTop 3).const_sub 1
      simpa using ENNReal.tendsto_ofReal this
    exact le_of_tendsto' lim key

lemma norm_circle (t : ℝ) : ‖circle t‖ = 1 / (2 * Real.pi) := by
  have hpi := Real.pi_pos
  rw [circle, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

lemma sphere_subset : Metric.sphere (0 : ℂ) (1 / (2 * Real.pi)) ⊆ circle '' Icc 0 1 := by
  intro z hz
  have hpi := Real.pi_pos
  have hn : ‖z‖ = 1 / (2 * Real.pi) := by simpa using hz
  have e := Complex.norm_mul_exp_arg_mul_I z
  by_cases h : 0 ≤ Complex.arg z
  · refine ⟨Complex.arg z / (2 * Real.pi), ⟨by positivity, ?_⟩, ?_⟩
    · rw [div_le_one (by positivity)]; linarith [Complex.arg_le_pi z]
    · rw [circle, mul_div_cancel₀ _ (by positivity), ← hn, mul_comm Complex.I, e]
  · push Not at h
    refine ⟨Complex.arg z / (2 * Real.pi) + 1, ⟨?_, ?_⟩, ?_⟩
    · have : -1 ≤ Complex.arg z / (2 * Real.pi) := by
        rw [le_div_iff₀ (by positivity)]; linarith [Complex.neg_pi_lt_arg z]
      linarith
    · have : Complex.arg z / (2 * Real.pi) < 0 := div_neg_of_neg_of_pos h (by positivity)
      linarith
    · rw [circle, mul_add, mul_div_cancel₀ _ (by positivity), ← hn]
      push_cast; rw [mul_add, Complex.exp_add, show Complex.I * (2 * Real.pi * 1) = 2 * Real.pi * Complex.I by ring,
        Complex.exp_two_pi_mul_I, mul_one, mul_comm Complex.I, e]

end ConvexCover
