module

public import FiveCircuits.Facts
public import TwoCuts.Area

@[expose] public section

/-! The hexagon and its area (`docs/0012` §3, §9). -/

open MeasureTheory Set
open ConvexCover (cr)
open SmallCover
open TwoCuts (sn sn_err sin_of_good good sine good256)
namespace FiveCircuits

/-- The hexagon: two strips, with normals at 0 and 87.5 degrees, and two cuts, with normals at 50 and 37.5 degrees. -/
def hex : Set ℂ := {z | dot (e 0) z ∈ Icc 0 w₁ ∧ dot (e (Real.pi / 1152 * 560)) z ∈ Icc 0 w₂ ∧ dot (e (Real.pi / 1152 * 320)) z ≤ cc ∧ dd ≤ dot (e (Real.pi / 1152 * 240)) z}

lemma below_convex (n : ℂ) (b : ℝ) : Convex ℝ {z | dot n z ≤ b} := by
  intro x hx y hy s t hs ht hst
  have e : dot n (s • x + t • y) = s * dot n x + t * dot n y := by simp [dot]; ring
  have := (convex_Iic b) hx hy hs ht hst
  simpa only [Set.mem_ofPred_eq, e, smul_eq_mul, Set.mem_Iic] using this
lemma above_convex (n : ℂ) (a : ℝ) : Convex ℝ {z | a ≤ dot n z} := by
  intro x hx y hy s t hs ht hst
  have e : dot n (s • x + t • y) = s * dot n x + t * dot n y := by simp [dot]; ring
  have := (convex_Ici a) hx hy hs ht hst
  simpa only [Set.mem_ofPred_eq, e, smul_eq_mul, Set.mem_Ici] using this
lemma convex_hex : Convex ℝ hex := (TwoCuts.strip_convex _ _ _).inter ((TwoCuts.strip_convex _ _ _).inter ((below_convex _ _).inter (above_convex _ _)))

/-! The corners of the outer hexagon: the normals over 2^20, rounded, and each side moved out by 1/2^20. -/
noncomputable def q0 : ℂ := ⟨350641507919 / 1099511627776, 50979884357426951 / 220797328020209664⟩
noncomputable def q1 : ℂ := ⟨27174103450826589 / 175463679920177152, 64664126102120091 / 175463679920177152⟩
noncomputable def q2 : ℂ := ⟨-1 / 1048576, 206124027189 / 549232574464⟩
noncomputable def q3 : ℂ := ⟨-1 / 1048576, 47367272005 / 669340663808⟩
noncomputable def q4 : ℂ := ⟨12405177485601925 / 220797241981403136, -180609878239279 / 73599080660467712⟩
noncomputable def q5 : ℂ := ⟨350641507919 / 1099511627776, -8019370400413499 / 575912096001163264⟩

theorem good336 : good 336 223309112981797 = true := by decide +kernel

/-- What the six sides say with rational normals. -/
lemma hex_sides {z : ℂ} (hz : z ∈ hex) : (-(1 / 1048576) ≤ z.re ∧ z.re ≤ 350641507919 / 1099511627776)
    ∧ (-(1 / 1048576) ≤ 22869 / 524288 * z.re + 523789 / 524288 * z.im ∧ 22869 / 524288 * z.re + 523789 / 524288 * z.im ≤ 6441375135 / 17179869184)
    ∧ 168503 / 262144 * z.re + 100407 / 131072 * z.im ≤ 209930477841 / 549755813888 ∧ 23683220057 / 549755813888 ≤ 831891 / 1048576 * z.re + 638333 / 1048576 * z.im := by
  obtain ⟨a, b, c, d⟩ := hz
  have c1 : Real.cos (Real.pi / 1152 * 560) = sn 16 := by rw [sn, ← Real.cos_pi_div_two_sub]; congr 1; push_cast; ring
  have c2 : Real.cos (Real.pi / 1152 * 320) = Real.sin (Real.pi / 1152 * (256:ℕ)) := by rw [← Real.cos_pi_div_two_sub]; congr 1; push_cast; ring
  have c3 : Real.cos (Real.pi / 1152 * 240) = Real.sin (Real.pi / 1152 * (336:ℕ)) := by rw [← Real.cos_pi_div_two_sub]; congr 1; push_cast; ring
  have s1 : Real.sin (Real.pi / 1152 * 560) = sn 560 := by rw [sn]; push_cast; rfl
  have s2 : Real.sin (Real.pi / 1152 * 320) = sn 320 := by rw [sn]; push_cast; rfl
  have s3 : Real.sin (Real.pi / 1152 * 240) = sn 240 := by rw [sn]; push_cast; rfl
  have e1 := abs_le.1 (sn_err (show 16 ≤ 32 by norm_num)); have e2 := abs_le.1 cA_err; have e3 := abs_le.1 (sin_of_good good256); have e4 := abs_le.1 cC_err
  have e5 := abs_le.1 (sin_of_good good336); have e6 := abs_le.1 cB_err
  rw [show sine 16 = 12277766042791 by decide +kernel] at e1
  simp only [dot, e, Real.cos_zero, Real.sin_zero, one_mul, zero_mul, add_zero, Set.mem_Icc] at a b c d
  rw [c1, s1] at b; rw [c2, s2] at c; rw [c3, s3] at d
  set A := sn 16; set B := sn 560; set C := Real.sin (Real.pi / 1152 * (256:ℕ)); set D := sn 320; set G := Real.sin (Real.pi / 1152 * (336:ℕ)); set H := sn 240
  simp only [w₁, w₂, cc, dd, W1, W2, cCut, dCut, cA, cB, cC] at a b c d e2 e4 e6
  norm_num at a b c d e1 e2 e3 e4 e5 e6
  obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b
  have A0 : 0 ≤ A := by linarith [e1.1]
  have A1 : A ≤ 1 / 10 := by linarith [e1.2]
  have B1 : 9 / 10 ≤ B := by linarith [e2.1]
  have y1 : z.im ≤ 1 / 2 := by
    by_contra! g; nlinarith [mul_nonneg A0 a1, mul_le_mul_of_nonneg_right B1 (by linarith : (0:ℝ) ≤ z.im)]
  have y0 : -(1 / 2) ≤ z.im := by
    by_contra! g; nlinarith [mul_le_mul A1 a2 a1 (by norm_num : (0:ℝ) ≤ 1 / 10), mul_le_mul_of_nonneg_right B1 (by linarith : (0:ℝ) ≤ -z.im)]
  have k : ∀ (u v q : ℝ), |u - v| ≤ 1 / 2097152 + 1 / 2 ^ 47 → |q| ≤ 1 / 2 → |u * q - v * q| ≤ 1 / 4194304 + 1 / 2 ^ 48 := by
    intro u v q h1 h2; rw [← sub_mul, abs_mul]
    calc |u - v| * |q| ≤ (1 / 2097152 + 1 / 2 ^ 47) * (1 / 2) := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = _ := by norm_num
  have xa : |z.re| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith
  have ya : |z.im| ≤ 1 / 2 := abs_le.2 ⟨y0, y1⟩
  have k1 := abs_le.1 (k A (22869 / 524288) z.re (by rw [abs_le]; constructor <;> norm_num <;> linarith [e1.1, e1.2]) xa)
  have k2 := abs_le.1 (k B (523789 / 524288) z.im (by rw [abs_le]; constructor <;> norm_num <;> linarith [e2.1, e2.2]) ya)
  have k3 := abs_le.1 (k C (168503 / 262144) z.re (by rw [abs_le]; constructor <;> norm_num <;> linarith [e3.1, e3.2]) xa)
  have k4 := abs_le.1 (k D (100407 / 131072) z.im (by rw [abs_le]; constructor <;> norm_num <;> linarith [e4.1, e4.2]) ya)
  have k5 := abs_le.1 (k G (831891 / 1048576) z.re (by rw [abs_le]; constructor <;> norm_num <;> linarith [e5.1, e5.2]) xa)
  have k6 := abs_le.1 (k H (638333 / 1048576) z.im (by rw [abs_le]; constructor <;> norm_num <;> linarith [e6.1, e6.2]) ya)
  norm_num at k1 k2 k3 k4 k5 k6
  refine ⟨⟨by linarith, by linarith⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> norm_num <;> linarith [k1.1, k1.2, k2.1, k2.2, k3.1, k3.2, k4.1, k4.2, k5.1, k5.2, k6.1, k6.2]

lemma hex_subset : hex ⊆ piece q0 (q1 - q0) (q2 - q0) ∪ piece q0 (q2 - q0) (q3 - q0) ∪ (piece q0 (q3 - q0) (q4 - q0) ∪ piece q0 (q4 - q0) (q5 - q0)) := by
  intro x hx
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, c1, c2⟩ := hex_sides hx
  clear hx
  rcases le_total 0 (cr (x - q0) (q2 - q0)) with s2 | s2
  · left; left; apply mem_piece <;> simp only [cr, q0, q1, q2, Complex.sub_re, Complex.sub_im] at * <;> first | (norm_num; done) | linarith
  rcases le_total 0 (cr (x - q0) (q3 - q0)) with s3 | s3
  · left; right; apply mem_piece <;> simp only [cr, q0, q2, q3, Complex.sub_re, Complex.sub_im] at * <;> first | (norm_num; done) | linarith
  rcases le_total 0 (cr (x - q0) (q4 - q0)) with s4 | s4
  · right; left; apply mem_piece <;> simp only [cr, q0, q3, q4, Complex.sub_re, Complex.sub_im] at * <;> first | (norm_num; done) | linarith
  · right; right; apply mem_piece <;> simp only [cr, q0, q4, q5, Complex.sub_re, Complex.sub_im] at * <;> first | (norm_num; done) | linarith

theorem volume_hex : volume hex < ENNReal.ofReal 0.107 := by
  have c1 : 0 < cr (q1 - q0) (q2 - q0) := by simp only [cr, q0, q1, q2, Complex.sub_re, Complex.sub_im]; norm_num
  have c2 : 0 < cr (q2 - q0) (q3 - q0) := by simp only [cr, q0, q2, q3, Complex.sub_re, Complex.sub_im]; norm_num
  have c3 : 0 < cr (q3 - q0) (q4 - q0) := by simp only [cr, q0, q3, q4, Complex.sub_re, Complex.sub_im]; norm_num
  have c4 : 0 < cr (q4 - q0) (q5 - q0) := by simp only [cr, q0, q4, q5, Complex.sub_re, Complex.sub_im]; norm_num
  calc volume hex ≤ _ := measure_mono hex_subset
    _ ≤ _ := (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) (measure_union_le _ _))
    _ ≤ _ := add_le_add (add_le_add (volume_piece q0 c1) (volume_piece q0 c2)) (add_le_add (volume_piece q0 c3) (volume_piece q0 c4))
    _ = ENNReal.ofReal ((100001 / 100000) ^ 2 * cr (q1 - q0) (q2 - q0) / 2 + (100001 / 100000) ^ 2 * cr (q2 - q0) (q3 - q0) / 2
        + ((100001 / 100000) ^ 2 * cr (q3 - q0) (q4 - q0) / 2 + (100001 / 100000) ^ 2 * cr (q4 - q0) (q5 - q0) / 2)) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    _ < _ := by
      rw [ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
      simp only [cr, q0, q1, q2, q3, q4, q5, Complex.sub_re, Complex.sub_im]; norm_num

end FiveCircuits
