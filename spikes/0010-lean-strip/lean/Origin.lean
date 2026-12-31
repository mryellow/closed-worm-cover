module

public import TwoCuts.Turn

@[expose] public section

/-! From any angle x, the sum of h over 144 places at equal angles is at most 1/(2 sin(π/144)). So the start can be the least width over all fine angles, and not only over the places. -/
open Set Finset SmallCover TwoCuts
namespace Strip

lemma e_add (x s : ℝ) : e (x + s) = e x * e s := by
  rw [e_eq, e_eq, e_eq, ← Complex.exp_add]; congr 1; push_cast; ring

theorem sum_any {γ : ℝ → ℂ} (hc : ContinuousOn γ (Icc 0 1)) (h01 : γ 0 = γ 1) (hv : eVariationOn γ (Icc 0 1) ≤ 1) {N : ℕ} (hN : 2 ≤ N) (x : ℝ) :
    ∑ k ∈ range N, supp (γ '' Icc 0 1) (e (x + 2 * Real.pi / N * k)) ≤ 1 / (2 * Real.sin (Real.pi / N)) := by
  have hpi := Real.pi_pos
  have N0 : (0:ℝ) < N := by positivity
  have hs : 0 < Real.sin (Real.pi / N) := by
    apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
    rw [div_lt_iff₀ N0]; have : (2:ℝ) ≤ N := by exact_mod_cast hN
    nlinarith
  set ω : ℂ := e (2 * Real.pi / N) with hω
  have pw : ∀ k : ℕ, e (x + 2 * Real.pi / N * k) = e x * ω ^ k := by
    intro k; rw [e_add]; congr 1; rw [hω, e_eq, e_eq, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have nm : ‖ω - 1‖ = 2 * Real.sin (Real.pi / N) := by
    rw [hω, e_eq, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_of_nonneg] <;> rw [show 2 * Real.pi / N / 2 = Real.pi / N by ring]; positivity
  have ne : ω - 1 ≠ 0 := by rw [← norm_pos_iff, nm]; positivity
  have ne1 : ω ≠ 1 := fun h ↦ ne (by rw [h, sub_self])
  have n1 : ∀ s, ‖e s‖ = 1 := fun s ↦ by rw [e_eq, mul_comm, Complex.norm_exp_ofReal_mul_I]
  have Nc : (N:ℂ) ≠ 0 := by exact_mod_cast N0.ne'
  have top : ω ^ N = 1 := by
    rw [hω, e_eq, ← Complex.exp_nat_mul, show (N:ℂ) * (Complex.I * ((2 * Real.pi / N : ℝ) : ℂ)) = 2 * Real.pi * Complex.I by push_cast; field_simp, Complex.exp_two_pi_mul_I]
  have gs : ∀ n, ∑ i ∈ range n, e x * ω ^ i = e x * ((ω ^ n - 1) / (ω - 1)) := fun n ↦ by rw [← Finset.mul_sum, geom_sum_eq ne1]
  have h := forced_length hc h01 zero_le_one (by simpa using hv) N (fun k ↦ e (x + 2 * Real.pi / N * k)) (fun k ↦ x + 2 * Real.pi / N * k) (fun _ ↦ 1)
    (fun i _ j _ hij ↦ by have : (i:ℝ) ≤ j := by exact_mod_cast hij
                          have h0 : 0 ≤ 2 * Real.pi / N := by positivity
                          have := mul_le_mul_of_nonneg_left this h0
                          simpa using this)
    (by push_cast; field_simp; ring) (fun _ _ ↦ zero_le_one) (fun _ _ ↦ by simp)
    (by simp only [pw]; rw [gs, top, sub_self, zero_div, mul_zero]) (e x * (-1 / (ω - 1))) (1 / (2 * Real.sin (Real.pi / N)))
    (fun k _ ↦ by
      simp only [pw]; rw [gs, ← mul_sub, ← sub_div, norm_mul, n1, one_mul, norm_div, nm, show ω ^ (k + 1) - 1 - -1 = ω ^ (k + 1) by ring, norm_pow, hω, n1, one_pow])
  simpa using h

/-- The greatest sum of h over the 144 places, over 2^40. -/
def anyM : ℕ := 25200950000000

/-- Of the 1152 fine angles take the one with the least width. Counted from there, the width at every fine angle is at least that at 0, and the sum over the places is at most `anyM` over 2^40. -/
theorem start {γ : ℝ → ℂ} (hc : ContinuousOn γ (Icc 0 1)) (h01 : γ 0 = γ 1) (hv : eVariationOn γ (Icc 0 1) ≤ 1) :
    ∃ θ : ℝ, (∀ y : ℕ, supp (γ '' Icc 0 1) (e θ) + supp (γ '' Icc 0 1) (e (θ + Real.pi)) ≤
        supp (γ '' Icc 0 1) (e (θ + Real.pi / 1152 * y)) + supp (γ '' Icc 0 1) (e (θ + Real.pi / 1152 * y + Real.pi))) ∧
      ∑ k ∈ range 144, supp (γ '' Icc 0 1) (e (θ + Real.pi / 72 * k)) ≤ anyM / 2 ^ 40 := by
  set H : ℝ → ℝ := fun s ↦ supp (γ '' Icc 0 1) (e s) with hH
  set w : ℕ → ℝ := fun y ↦ H (Real.pi / 1152 * y) + H (Real.pi / 1152 * y + Real.pi) with hw
  have per : ∀ s, H (s + 2 * Real.pi) = H s := fun s ↦ by simp only [hH, e_period]
  have wp : ∀ y, w (y + 1152) = w y := by
    intro y; simp only [hw]
    rw [show Real.pi / 1152 * ((y + 1152 : ℕ) : ℝ) = Real.pi / 1152 * y + Real.pi by push_cast; ring,
      show Real.pi / 1152 * (y:ℝ) + Real.pi + Real.pi = Real.pi / 1152 * y + 2 * Real.pi by ring, per]; ring
  have wm : ∀ y, w y = w (y % 1152) := by
    intro y; induction y using Nat.strong_induction_on with
    | _ y ih =>
      rcases lt_or_ge y 1152 with h | h
      · rw [Nat.mod_eq_of_lt h]
      · obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le' h
        rw [wp, Nat.add_mod_right]; exact ih z (by omega)
  obtain ⟨j, -, hj⟩ := (range 1152).exists_min_image w ⟨0, by simp⟩
  refine ⟨Real.pi / 1152 * j, fun y ↦ ?_, ?_⟩
  · have a := hj ((j + y) % 1152) (Finset.mem_range.2 (Nat.mod_lt _ (by norm_num)))
    rw [← wm] at a; simp only [hw, hH] at a
    rw [show Real.pi / 1152 * ((j + y : ℕ) : ℝ) = Real.pi / 1152 * j + Real.pi / 1152 * y by push_cast; ring] at a
    exact a
  · have a := sum_any hc h01 hv (N := 144) (by norm_num) (Real.pi / 1152 * j)
    rw [show 2 * Real.pi / ((144:ℕ):ℝ) = Real.pi / 72 by push_cast; ring] at a
    refine a.trans ?_
    have p1 := Real.pi_gt_d20; have p2 := Real.pi_lt_d20
    set y := Real.pi / ((144:ℕ):ℝ) with hy
    have ey : Real.pi = 144 * y := by rw [hy]; push_cast; ring
    have y0 : 3.14159265358979323846 / 144 < y := by linarith
    have y1 : y < 3.14159265358979323847 / 144 := by linarith
    have yp : 0 < y := lt_trans (by norm_num) y0
    have s := Real.sin_gt_sub_cube yp
    have c : y ^ 3 ≤ (3.14159265358979323847 / 144) ^ 3 := pow_le_pow_left₀ yp.le y1.le 3
    have low : 3.14159265358979323846 / 144 - (3.14159265358979323847 / 144) ^ 3 / 6 < Real.sin y := by linarith
    have lp : (0:ℝ) < 3.14159265358979323846 / 144 - (3.14159265358979323847 / 144) ^ 3 / 6 := by norm_num
    calc 1 / (2 * Real.sin y) ≤ 1 / (2 * (3.14159265358979323846 / 144 - (3.14159265358979323847 / 144) ^ 3 / 6)) :=
          one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left low.le (by norm_num))
      _ ≤ (anyM : ℝ) / 2 ^ 40 := by unfold anyM; norm_num

end Strip
