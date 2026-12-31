module
public import Leaf
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section
/-! Each sine of the check is right to within 1/2^48. -/
open Finset
namespace Cut

/-- The first 15 terms of the sine's series, on fractions. -/
def ser (q : ℚ) : ℚ := ∑ j ∈ range 15, (-1) ^ j * q ^ (2 * j + 1) / (2 * j + 1).factorial

lemma im_exp (q : ℝ) (n : ℕ) : (∑ m ∈ range (2 * n), (Complex.I * q) ^ m / m.factorial).im = ∑ j ∈ range n, (-1) ^ j * q ^ (2 * j + 1) / (2 * j + 1).factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, Complex.add_im, Complex.add_im, ih, Finset.sum_range_succ]
    have a : (Complex.I * q) ^ (2 * n) / ((2 * n).factorial : ℂ) = (((-1) ^ n * q ^ (2 * n) / (2 * n).factorial : ℝ) : ℂ) := by
      rw [mul_pow, pow_mul, Complex.I_sq]; push_cast; ring
    have b : (Complex.I * q) ^ (2 * n + 1) / ((2 * n + 1).factorial : ℂ) = (((-1) ^ n * q ^ (2 * n + 1) / (2 * n + 1).factorial : ℝ) : ℂ) * Complex.I := by
      rw [mul_pow, pow_succ Complex.I, pow_mul, Complex.I_sq]; push_cast; ring
    rw [a, b, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im]; ring

lemma sin_ser (q : ℚ) (h0 : 0 ≤ q) (h2 : q ≤ 2) : |Real.sin q - ser q| ≤ 1 / 10 ^ 22 := by
  have nq : ‖Complex.I * ((q:ℝ):ℂ)‖ = q := by rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg (by exact_mod_cast h0)]
  have q2 : (q:ℝ) ≤ 2 := by exact_mod_cast h2
  have q0 : (0:ℝ) ≤ q := by exact_mod_cast h0
  have h := Complex.exp_bound' (x := Complex.I * ((q:ℝ):ℂ)) (n := 2 * 15) (by rw [nq]; push_cast; rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; linarith)
  have i := (Complex.abs_im_le_norm _).trans h
  rw [Complex.sub_im, im_exp, nq] at i
  have es : (Complex.exp (Complex.I * ((q:ℝ):ℂ))).im = Real.sin q := by rw [mul_comm, Complex.exp_ofReal_mul_I_im]
  rw [es] at i
  have ec : ((ser q : ℚ) : ℝ) = ∑ j ∈ range 15, (-1) ^ j * (q:ℝ) ^ (2 * j + 1) / (2 * j + 1).factorial := by simp only [ser]; push_cast; rfl
  rw [ec]; refine i.trans ?_
  have : (q:ℝ) ^ (2 * 15) ≤ 2 ^ (2 * 15) := pow_le_pow_left₀ q0 q2 _
  calc (q:ℝ) ^ (2 * 15) / ((2 * 15).factorial : ℝ) * 2 ≤ 2 ^ (2 * 15) / ((2 * 15).factorial : ℝ) * 2 := by gcongr
    _ ≤ 1 / 10 ^ 22 := by norm_num [Nat.factorial]

/-- The angle of `k` steps, nearly. -/
def ang (k : ℕ) : ℚ := 314159265358979323846 * k / (100000000000000000000 * 1152)
def good (k s : ℕ) : Bool := k ≤ 600 && |ser (ang k) * 2 ^ 48 - s| ≤ 9999 / 10000

lemma sin_of_good {k s : ℕ} (h : good k s = true) : |Real.sin (Real.pi / 1152 * k) * 2 ^ 48 - s| ≤ 1 := by
  simp only [good, Bool.and_eq_true, decide_eq_true_eq] at h
  have k6 : (k:ℝ) ≤ 600 := by exact_mod_cast h.1
  have k0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have p1 := Real.pi_gt_d20; have p2 := Real.pi_lt_d20
  have ea : ((ang k : ℚ) : ℝ) = 3.14159265358979323846 / 1152 * k := by simp only [ang]; push_cast; ring
  have a := sin_ser (ang k) (by unfold ang; positivity) (by
    have : ((ang k : ℚ) : ℝ) ≤ 2 := by rw [ea]; nlinarith
    exact_mod_cast this)
  have b := Real.abs_sin_sub_sin_le (Real.pi / 1152 * k) (ang k)
  have c : |Real.pi / 1152 * k - (ang k : ℚ)| ≤ 1 / 10 ^ 20 := by
    rw [ea, abs_le]; constructor <;> nlinarith
  have d : |((ser (ang k) : ℚ) : ℝ) * 2 ^ 48 - s| ≤ 9999 / 10000 := by
    have := (Rat.cast_le (K := ℝ)).2 h.2; push_cast at this; exact this
  have b' := b.trans c
  rw [abs_le] at a b' d ⊢
  norm_num at a b' d ⊢
  constructor <;> linarith [a.1, a.2, b'.1, b'.2, d.1, d.2]

theorem table_good : ((List.range 33).all fun k ↦ good k (Leaf.sine k)) = true := by decide +kernel
theorem sine_err {k : ℕ} (hk : k ≤ 32) : |Real.sin (Real.pi / 1152 * k) * 2 ^ 48 - Leaf.sine k| ≤ 1 :=
  sin_of_good (List.all_eq_true.1 table_good k (List.mem_range.2 (by omega)))
/-- The sines of 85, 35 and 50 degrees, and the two that stand by themselves. -/
theorem others : (good 544 Leaf.cA && good 224 Leaf.cB && good 320 Leaf.cC && Leaf.s16 == Leaf.sine 16 && Leaf.s32 == Leaf.sine 32 && Leaf.one == 2 ^ 48) = true := by decide +kernel

end Cut
