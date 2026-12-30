module

public import SmallCover.Plane
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

@[expose] public section

/-! Step 4 of Lemma 2 of `docs/0008` §5. -/

open Set Finset
namespace SmallCover

/-- Step 4: the mean of `|f · u|` over the directions `u` is the same multiple of `|f|` for every `f`. -/
noncomputable def meanCos : ℝ := ∫ t in (0:ℝ)..2 * Real.pi, |Real.cos t|
lemma meanCos_pos : 0 < meanCos := by
  apply intervalIntegral.integral_pos (by positivity) (by fun_prop) (fun _ _ ↦ abs_nonneg _)
  exact ⟨0, ⟨le_rfl, by positivity⟩, by simp⟩
lemma mean_dot (f : ℂ) : ∫ t in (0:ℝ)..2 * Real.pi, |dot (e t) f| = ‖f‖ * meanCos := by
  have h : ∀ t, |dot (e t) f| = ‖f‖ * |Real.cos (t - f.arg)| := by
    intro t
    rw [← abs_of_nonneg (norm_nonneg f), ← abs_mul, Real.cos_sub]
    congr 1
    have h1 := Complex.norm_mul_cos_arg f; have h2 := Complex.norm_mul_sin_arg f
    simp only [dot, e]; linear_combination (-Real.cos t) * h1 - Real.sin t * h2
  simp_rw [h]
  rw [intervalIntegral.integral_const_mul]; congr 1
  rw [intervalIntegral.integral_comp_sub_right (fun t ↦ |Real.cos t|)]
  have per : Function.Periodic (fun t ↦ |Real.cos t|) (2 * Real.pi) := fun t ↦ by simp
  have := per.intervalIntegral_add_eq (0 - f.arg) 0
  rw [meanCos]; convert this using 2 <;> ring


end SmallCover
