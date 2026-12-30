module

public import SmallCover.Length
public import TwoCuts.Const
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-! In place of Cauchy's formula: at some turn, the sum of h over 144 places at equal angles is hardly over 72/π. -/
open Set Finset SmallCover
namespace TwoCuts

lemma e_eq (s : ℝ) : e s = Complex.exp (Complex.I * s) := by
  apply Complex.ext <;> simp [e, Complex.exp_re, Complex.exp_im]

/-- `N` unit vectors at equal angles. -/
lemma sum_all {γ : ℝ → ℂ} (hc : ContinuousOn γ (Icc 0 1)) (h01 : γ 0 = γ 1) (hv : eVariationOn γ (Icc 0 1) ≤ 1) {N : ℕ} (hN : 2 ≤ N) :
    ∑ k ∈ range N, supp (γ '' Icc 0 1) (e (2 * Real.pi / N * k)) ≤ 1 / (2 * Real.sin (Real.pi / N)) := by
  have hpi := Real.pi_pos
  have N0 : (0:ℝ) < N := by positivity
  have hs : 0 < Real.sin (Real.pi / N) := by
    apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
    rw [div_lt_iff₀ N0]; have : (2:ℝ) ≤ N := by exact_mod_cast hN
    nlinarith
  set ω : ℂ := e (2 * Real.pi / N) with hω
  have pw : ∀ k : ℕ, e (2 * Real.pi / N * k) = ω ^ k := by
    intro k; rw [hω, e_eq, e_eq, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have nm : ‖ω - 1‖ = 2 * Real.sin (Real.pi / N) := by
    rw [hω, e_eq, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_of_nonneg] <;> rw [show 2 * Real.pi / N / 2 = Real.pi / N by ring]; positivity
  have ne : ω - 1 ≠ 0 := by rw [← norm_pos_iff, nm]; positivity
  have ne1 : ω ≠ 1 := fun h ↦ ne (by rw [h, sub_self])
  have n1 : ‖ω‖ = 1 := by rw [hω, e_eq, mul_comm, Complex.norm_exp_ofReal_mul_I]
  have top : ω ^ N = 1 := by
    rw [← pw, show 2 * Real.pi / N * N = 0 + 2 * Real.pi by field_simp; ring, e_period]; apply Complex.ext <;> simp [e]
  have h := forced_length hc h01 zero_le_one (by simpa using hv) N (fun k ↦ e (2 * Real.pi / N * k)) (fun k ↦ 2 * Real.pi / N * k) (fun _ ↦ 1)
    (fun i _ j _ hij ↦ by have : (i:ℝ) ≤ j := by exact_mod_cast hij
                          have : 0 ≤ 2 * Real.pi / N := by positivity
                          exact mul_le_mul_of_nonneg_left ‹(i:ℝ) ≤ j› this)
    (by push_cast; field_simp; ring) (fun _ _ ↦ zero_le_one) (fun _ _ ↦ by simp)
    (by simp only [pw]; rw [geom_sum_eq ne1, top, sub_self, zero_div]) (-1 / (ω - 1)) (1 / (2 * Real.sin (Real.pi / N)))
    (fun k _ ↦ by
      simp only [pw]; rw [geom_sum_eq ne1, ← sub_div, norm_div, nm, show ω ^ (k + 1) - 1 - -1 = ω ^ (k + 1) by ring, norm_pow, n1, one_pow])
  simpa using h

lemma sum_blocks (f : ℕ → ℝ) (m n : ℕ) : ∑ k ∈ range (m * n), f k = ∑ j ∈ range m, ∑ k ∈ range n, f (j + m * k) := by
  rw [Finset.sum_comm]
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]; congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [add_comm]

/-- At some turn `x` the sum over 144 places is at most 1/(2m sin(π/(144m))). -/
theorem exists_turn {γ : ℝ → ℂ} (hc : ContinuousOn γ (Icc 0 1)) (h01 : γ 0 = γ 1) (hv : eVariationOn γ (Icc 0 1) ≤ 1) {m : ℕ} (hm : 0 < m) :
    ∃ x : ℝ, ∑ k ∈ range 144, supp (γ '' Icc 0 1) (e (x + Real.pi / 72 * k)) ≤ 1 / (2 * m * Real.sin (Real.pi / (144 * m))) := by
  have m0 : (0:ℝ) < m := by exact_mod_cast hm
  have h := sum_all hc h01 hv (N := m * 144) (by omega)
  rw [sum_blocks] at h
  by_contra! hx
  have : ∑ j ∈ range m, 1 / (2 * m * Real.sin (Real.pi / (144 * m))) < ∑ j ∈ range m, ∑ k ∈ range 144, supp (γ '' Icc 0 1) (e (2 * Real.pi / (m * 144 : ℕ) * (j + m * k : ℕ))) := by
    refine Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.2 hm⟩ fun j _ ↦ (hx (2 * Real.pi / (m * 144 : ℕ) * j)).trans_le (le_of_eq ?_)
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 2; push_cast; field_simp; ring
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
  have e1 : (m:ℝ) * (1 / (2 * m * Real.sin (Real.pi / (144 * m)))) = 1 / (2 * Real.sin (Real.pi / (m * 144 : ℕ))) := by
    push_cast; rw [mul_comm (m:ℝ) 144]
    generalize Real.sin (Real.pi / (144 * m)) = S
    rw [show (m:ℝ) * (1 / (2 * m * S)) = m * (m:ℝ)⁻¹ * (1 / (2 * S)) by rw [mul_right_comm 2, one_div, one_div, mul_inv]; ring, mul_inv_cancel₀ m0.ne', one_mul]
  rw [e1] at this; linarith

/-- The bound in the units of the check: `bigM` over 2^40. -/
theorem exists_turn_num {γ : ℝ → ℂ} (hc : ContinuousOn γ (Icc 0 1)) (h01 : γ 0 = γ 1) (hv : eVariationOn γ (Icc 0 1) ≤ 1) :
    ∃ x : ℝ, ∑ k ∈ range 144, supp (γ '' Icc 0 1) (e (x + Real.pi / 72 * k)) ≤ bigM / 2 ^ 40 := by
  obtain ⟨x, h⟩ := exists_turn hc h01 hv (m := 1000) (by norm_num)
  refine ⟨x, h.trans ?_⟩
  have p1 := Real.pi_gt_d20; have p2 := Real.pi_lt_d20
  set y := Real.pi / (144 * (1000:ℕ)) with hy
  have ey : Real.pi = 144000 * y := by rw [hy]; push_cast; ring
  have y0 : 3.14159265358979323846 / 144000 < y := by linarith
  have y1 : y < 3.14159265358979323847 / 144000 := by linarith
  have yp : 0 < y := lt_trans (by norm_num) y0
  have s := Real.sin_gt_sub_cube yp
  have c : y ^ 3 ≤ (3.14159265358979323847 / 144000) ^ 3 := pow_le_pow_left₀ yp.le y1.le 3
  have low : 3.14159265358979323846 / 144000 - (3.14159265358979323847 / 144000) ^ 3 / 6 < Real.sin y := by linarith
  have lp : (0:ℝ) < 3.14159265358979323846 / 144000 - (3.14159265358979323847 / 144000) ^ 3 / 6 := by norm_num
  calc 1 / (2 * ((1000:ℕ):ℝ) * Real.sin y) ≤ 1 / (2 * ((1000:ℕ):ℝ) * (3.14159265358979323846 / 144000 - (3.14159265358979323847 / 144000) ^ 3 / 6)) := by
        apply one_div_le_one_div_of_le
        · push_cast; positivity
        · exact mul_le_mul_of_nonneg_left low.le (by positivity)
    _ ≤ (bigM : ℝ) / 2 ^ 40 := by unfold bigM; norm_num

end TwoCuts
