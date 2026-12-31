module
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FunProp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Topology.Order.Real

@[expose] public section
/-! S1: a closed curve is at least as long as a balanced set of directions forces it to be (Lemma 2 of `spikes/0005-cover-loop/ARGUMENT.md`),
without mixed area. -/
open Set Finset
namespace Cover

def dot (a b : ℂ) : ℝ := a.re * b.re + a.im * b.im
/-- The unit vector at an angle. -/
noncomputable def e (s : ℝ) : ℂ := ⟨Real.cos s, Real.sin s⟩
/-- The support function of a set. -/
noncomputable def supp (K : Set ℂ) (v : ℂ) : ℝ := sSup (dot v '' K)

lemma dot_sub (a b c : ℂ) : dot a (b - c) = dot a b - dot a c := by simp [dot]; ring
lemma sub_dot (a b c : ℂ) : dot (a - b) c = dot a c - dot b c := by simp [dot]; ring
lemma add_dot (a b c : ℂ) : dot (a + b) c = dot a c + dot b c := by simp [dot]; ring
lemma smul_dot (r : ℝ) (a b : ℂ) : dot (r • a) b = r * dot a b := by simp [dot]; ring
lemma dot_le (a b : ℂ) : dot a b ≤ ‖a‖ * ‖b‖ := by
  have h := Complex.abs_re_le_norm (a * (starRingEnd ℂ) b)
  rw [norm_mul, RCLike.norm_conj] at h
  refine le_trans (le_trans (le_of_eq ?_) (le_abs_self _)) h
  simp [dot]
lemma continuous_dot (v : ℂ) : Continuous (dot v) := by unfold dot; fun_prop
lemma e_period (s : ℝ) : e (s + 2 * Real.pi) = e s := by simp [e]


end Cover
