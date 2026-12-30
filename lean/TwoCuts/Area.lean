module

public import TwoCuts.Facts
public import SmallCover.Area

@[expose] public section

/-! The hexagon and its area (`docs/0010` §3, §9). -/

open MeasureTheory Set
open ConvexCover (cr)
open SmallCover
namespace TwoCuts

/-- The hexagon: three strips, with normals at 0, 85 and 50 degrees. -/
def hex : Set ℂ := {z | dot (e 0) z ∈ Icc 0 w₁ ∧ dot (e (Real.pi / 1152 * 544)) z ∈ Icc 0 w₂ ∧ dot (e (Real.pi / 1152 * 320)) z ∈ Icc lo hi}

lemma strip_convex (n : ℂ) (a b : ℝ) : Convex ℝ {z | dot n z ∈ Icc a b} := by
  intro x hx y hy s t hs ht hst
  have e : dot n (s • x + t • y) = s * dot n x + t * dot n y := by simp [dot]; ring
  have := (convex_Icc a b) hx hy hs ht hst
  simpa only [Set.mem_ofPred_eq, e, smul_eq_mul] using this
lemma convex_hex : Convex ℝ hex := (strip_convex _ _ _).inter ((strip_convex _ _ _).inter (strip_convex _ _ _))

/-! The corners of the outer hexagon: the normals over 2^20, rounded, and each side moved out by 1/2^20. -/
noncomputable def q0 : ℂ := ⟨174993235011 / 549755813888, 24581905186977691 / 110398664010104832⟩
noncomputable def q1 : ℂ := ⟨52944944798745187 / 330644710462849024, 235020558955539813 / 661289420925698048⟩
noncomputable def q2 : ℂ := ⟨-1 / 1048576, 404621418987 / 1095327809536⟩
noncomputable def q3 : ℂ := ⟨-1 / 1048576, 27487416131 / 842274963456⟩
noncomputable def q4 : ℂ := ⟨14356554139040595 / 330644710462849024, -2512692628320203 / 661289420925698048⟩
noncomputable def q5 : ℂ := ⟨174993235011 / 549755813888, -15993006510234167 / 574267226606010368⟩

theorem good256 : good 256 180928627466417 = true := by decide +kernel

/-- What the three strips say with rational normals. -/
lemma hex_sides {z : ℂ} (hz : z ∈ hex) : (-(1 / 1048576) ≤ z.re ∧ z.re ≤ 174993235011 / 549755813888) ∧ (-(1 / 1048576) ≤ 91389 / 1048576 * z.re + 522293 / 524288 * z.im ∧ 91389 / 1048576 * z.re + 522293 / 524288 * z.im ≤ 202310663799 / 549755813888)
    ∧ (27486742119 / 1099511627776 ≤ 168503 / 262144 * z.re + 100407 / 131072 * z.im ∧ 168503 / 262144 * z.re + 100407 / 131072 * z.im ≤ 412512132767 / 1099511627776) := by
  obtain ⟨a, b, c⟩ := hz
  have pi0 := Real.pi_pos
  have c85 : Real.cos (Real.pi / 1152 * 544) = sn 32 := by rw [sn, ← Real.cos_pi_div_two_sub]; congr 1; push_cast; ring
  have c50 : Real.cos (Real.pi / 1152 * 320) = Real.sin (Real.pi / 1152 * (256:ℕ)) := by rw [← Real.cos_pi_div_two_sub]; congr 1; push_cast; ring
  have s85 : Real.sin (Real.pi / 1152 * 544) = sn 544 := by rw [sn]; push_cast; rfl
  have s50 : Real.sin (Real.pi / 1152 * 320) = sn 320 := by rw [sn]; push_cast; rfl
  have e1 := abs_le.1 (sn_err (le_refl 32)); have e2 := abs_le.1 cA_err; have e3 := abs_le.1 (sin_of_good good256); have e4 := abs_le.1 cC_err
  rw [show sine 32 = 24532160660097 by decide +kernel] at e1
  simp only [dot, e, Real.cos_zero, Real.sin_zero, one_mul, zero_mul, add_zero, Set.mem_Icc] at a b c
  rw [c85, s85] at b; rw [c50, s50] at c
  set A := sn 32; set B := sn 544; set C := Real.sin (Real.pi / 1152 * (256:ℕ)); set D := sn 320
  simp only [w₁, w₂, lo, hi, W1, W2, cLo, cHi, cA, cC] at a b c e2 e4
  norm_num at a b c e1 e2 e3 e4
  obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b; obtain ⟨c1, c2⟩ := c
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
  have k1 := abs_le.1 (k A (91389 / 1048576) z.re (by rw [abs_le]; constructor <;> norm_num <;> linarith [e1.1, e1.2]) xa)
  have k2 := abs_le.1 (k B (522293 / 524288) z.im (by rw [abs_le]; constructor <;> norm_num <;> linarith [e2.1, e2.2]) ya)
  have k3 := abs_le.1 (k C (168503 / 262144) z.re (by rw [abs_le]; constructor <;> norm_num <;> linarith [e3.1, e3.2]) xa)
  have k4 := abs_le.1 (k D (100407 / 131072) z.im (by rw [abs_le]; constructor <;> norm_num <;> linarith [e4.1, e4.2]) ya)
  norm_num at k1 k2 k3 k4
  refine ⟨⟨by linarith, by linarith⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> norm_num <;> linarith [k1.1, k1.2, k2.1, k2.2, k3.1, k3.2, k4.1, k4.2]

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

theorem volume_hex : volume hex < ENNReal.ofReal 0.1075 := by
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

end TwoCuts
