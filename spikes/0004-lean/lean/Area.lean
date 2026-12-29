module
public import Mathlib.Analysis.Complex.Isometry
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic

@[expose] public section
open MeasureTheory Set Complex
namespace Worm

/-- The cross product. -/
def cr (p q : ℂ) : ℝ := p.re * q.im - p.im * q.re

/-- The open triangle `0 p q`. -/
def tri (p q : ℂ) : Set ℂ := {x | ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a + b < 1 ∧ x = a * p + b * q}

def std : Set ℂ := {z | 0 < z.re ∧ 0 < z.im ∧ z.re + z.im < 1}

lemma volume_std : volume std = ENNReal.ofReal (1 / 2) := by
  have h : std = Complex.measurableEquivRealProd ⁻¹'
      regionBetween (fun _ ↦ (0 : ℝ)) (fun x ↦ 1 - x) (Ioo 0 1) := by
    ext z
    simp only [std, regionBetween, mem_ofPred_eq, mem_preimage, Complex.measurableEquivRealProd_apply, mem_Ioo]
    constructor
    · rintro ⟨a, b, c⟩; exact ⟨⟨a, by linarith⟩, b, by linarith⟩
    · rintro ⟨⟨a, _⟩, b, c⟩; exact ⟨a, b, by linarith⟩
  have hc : Continuous fun x : ℝ ↦ 1 - x := by fun_prop
  rw [h, Complex.volume_preserving_equiv_real_prod.measure_preimage
      (measurableSet_regionBetween measurable_const hc.measurable measurableSet_Ioo).nullMeasurableSet,
    Measure.volume_eq_prod, volume_regionBetween_eq_integral]
  · congr 1
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    simp only [Pi.sub_apply, sub_zero]
    rw [intervalIntegral.integral_sub (by simp) (by simp)]; simp; norm_num
  · simp
  · exact (hc.integrableOn_Icc (a := 0) (b := 1)).mono_set Ioo_subset_Icc_self
  · exact measurableSet_Ioo
  · intro x hx; linarith [hx.2]

/-- The linear map with `1 ↦ p`, `i ↦ q`. -/
noncomputable def lin (p q : ℂ) : ℂ →ₗ[ℝ] ℂ :=
  Complex.reLm.smulRight p + Complex.imLm.smulRight q

lemma lin_apply (p q z : ℂ) : lin p q z = z.re * p + z.im * q := by simp [lin]

lemma det_lin (p q : ℂ) : LinearMap.det (lin p q) = cr p q := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, lin_apply, cr]; ring

lemma tri_eq (p q : ℂ) : tri p q = lin p q '' std := by
  ext x; constructor
  · rintro ⟨a, b, ha, hb, hab, rfl⟩; exact ⟨⟨a, b⟩, ⟨ha, hb, hab⟩, by simp [lin_apply]⟩
  · rintro ⟨z, ⟨ha, hb, hab⟩, rfl⟩; exact ⟨z.re, z.im, ha, hb, hab, lin_apply _ _ _⟩

lemma volume_tri {p q : ℂ} (h : 0 < cr p q) : volume (tri p q) = ENNReal.ofReal (cr p q / 2) := by
  rw [tri_eq, Measure.addHaar_image_linearMap, det_lin, volume_std, abs_of_pos h,
    ← ENNReal.ofReal_mul h.le]; congr 1; ring

lemma isOpen_std : IsOpen std :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt (Complex.continuous_re.add Complex.continuous_im) continuous_const))

lemma measurableSet_tri {p q : ℂ} (h : 0 < cr p q) : MeasurableSet (tri p q) := by
  rw [tri_eq]
  have hd : LinearMap.det (lin p q) ≠ 0 := by rw [det_lin]; exact h.ne'
  have := (LinearMap.equivOfDetNeZero (lin p q) hd).toContinuousLinearEquiv.toHomeomorph.isOpenMap _ isOpen_std
  exact this.measurableSet

lemma div_im_pos {p q : ℂ} (h : 0 < cr p q) : 0 < (q / p).im := by
  have hp : p ≠ 0 := by rintro rfl; simp [cr] at h
  have : (q / p).im = cr p q / normSq p := by rw [Complex.div_im, cr]; ring
  rw [this]; exact div_pos h (normSq_pos.2 hp)

/-- The angle from `p` to `q`. -/
noncomputable def ang (p q : ℂ) : ℝ := arg (q / p)

lemma ang_mem {p q : ℂ} (h : 0 < cr p q) : 0 < ang p q ∧ ang p q < Real.pi := by
  have h1 := div_im_pos h
  refine ⟨lt_of_le_of_ne (arg_nonneg_iff.2 h1.le) fun h0 ↦ ?_, lt_of_le_of_ne (arg_le_pi _) fun h0 ↦ ?_⟩
  · exact h1.ne' (arg_eq_zero_iff.1 h0.symm).2
  · exact h1.ne' (arg_eq_pi_iff.1 h0).2

lemma turn {p : ℂ} (hp : p ≠ 0) (q : ℂ) : q = (‖q‖ / ‖p‖ : ℝ) * exp (ang p q * I) * p := by
  have := Complex.norm_mul_exp_arg_mul_I (q / p)
  rw [norm_div] at this
  rw [ang, this, div_mul_cancel₀ _ hp]

lemma ne_zero {p q : ℂ} (h : 0 < cr p q) : p ≠ 0 ∧ q ≠ 0 := by
  constructor <;> rintro rfl <;> simp [cr] at h

lemma exp_inj {x y a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : (a : ℂ) * exp (x * I) = b * exp (y * I))
    (hxy : |x - y| < 2 * Real.pi) : x = y := by
  have hab : a = b := by
    have := congrArg norm h
    simpa [Complex.norm_exp_ofReal_mul_I, abs_of_pos ha, abs_of_pos hb] using this
  subst hab
  have h' := mul_left_cancel₀ (by exact_mod_cast ha.ne') h
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h'
  have hn' : x = y + n * (2 * Real.pi) := by
    have := congrArg Complex.im hn; simpa using this
  have h1 : |(n : ℝ)| < 1 := by
    have : x - y = n * (2 * Real.pi) := by linarith
    rw [this, abs_mul, abs_of_pos Real.two_pi_pos] at hxy
    nlinarith [Real.two_pi_pos]
  have : n = 0 := by
    have : |n| < 1 := by exact_mod_cast h1
    exact Int.abs_lt_one_iff.1 this
  simpa [this] using hn'

lemma ang_add {p x q : ℂ} (h1 : 0 < cr p x) (h2 : 0 < cr x q) (h : 0 < cr p q) :
    ang p q = ang p x + ang x q := by
  obtain ⟨hp, hx⟩ := ne_zero h1; obtain ⟨-, hq⟩ := ne_zero h2
  have e1 := turn hp q
  have e2 := turn hx q
  have e3 := turn hp x
  have a1 := ang_mem h; have a2 := ang_mem h1; have a3 := ang_mem h2
  have np := norm_pos_iff.2 hp; have nx := norm_pos_iff.2 hx; have nq := norm_pos_iff.2 hq
  refine exp_inj (a := ‖q‖ / ‖p‖) (b := ‖q‖ / ‖x‖ * (‖x‖ / ‖p‖)) (by positivity) (by positivity) ?_
    (abs_lt.2 ⟨by linarith, by linarith⟩)
  apply mul_right_cancel₀ hp
  rw [← e1]; push_cast; rw [add_mul, Complex.exp_add]
  push_cast at e2 e3
  linear_combination e2 + (‖q‖ / ‖x‖ * exp (ang x q * I) : ℂ) * e3

lemma tri_ang {p q x : ℂ} (h : 0 < cr p q) (hx : x ∈ tri p q) : 0 < cr p x ∧ 0 < ang p x ∧ ang p x < ang p q := by
  obtain ⟨a, b, ha, hb, -, rfl⟩ := hx
  have h1 : 0 < cr p (a * p + b * q) := by
    have : cr p (a * p + b * q) = b * cr p q := by simp [cr]; ring
    rw [this]; positivity
  have h2 : 0 < cr (a * p + b * q) q := by
    have : cr (a * p + b * q) q = a * cr p q := by simp [cr]; ring
    rw [this]; positivity
  refine ⟨h1, (ang_mem h1).1, ?_⟩
  rw [ang_add h1 h2 h]; linarith [(ang_mem h2).1]

/-- The angle turned through after `i` steps. -/
noncomputable def turned (p : ℕ → ℂ) (i : ℕ) : ℝ := ∑ j ∈ Finset.range i, ang (p j) (p (j + 1))

lemma turned_succ (p : ℕ → ℂ) (i : ℕ) : turned p (i + 1) = turned p i + ang (p i) (p (i + 1)) :=
  Finset.sum_range_succ _ _

variable {p : ℕ → ℂ} {n : ℕ}

lemma turned_spec (h : ∀ i < n, 0 < cr (p i) (p (i + 1))) (h0 : p 0 ≠ 0) {i : ℕ} (hi : i ≤ n) :
    p i ≠ 0 ∧ p i = (‖p i‖ / ‖p 0‖ : ℝ) * exp (turned p i * I) * p 0 := by
  induction i with
  | zero => simp [turned, h0]
  | succ i ih =>
    obtain ⟨hn, e⟩ := ih (by omega)
    refine ⟨(ne_zero (h i (by omega))).2, ?_⟩
    have e2 := turn hn (p (i + 1))
    nth_rewrite 3 [e] at e2
    rw [turned_succ]; push_cast at e2 ⊢; rw [add_mul, Complex.exp_add]
    have : (‖p i‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 hn).ne'
    refine e2.trans ?_
    field_simp

lemma turned_mono (h : ∀ i < n, 0 < cr (p i) (p (i + 1))) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) :
    turned p i ≤ turned p j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih => rw [turned_succ]; linarith [ih (by omega), (ang_mem (h j (by omega))).1]

lemma tri_disjoint (h : ∀ i < n, 0 < cr (p i) (p (i + 1))) (hw : turned p n ≤ 2 * Real.pi) {i j : ℕ}
    (hij : i < j) (hj : j < n) : Disjoint (tri (p i) (p (i + 1))) (tri (p j) (p (j + 1))) := by
  rw [Set.disjoint_left]
  intro x hx hx'
  have h0 : p 0 ≠ 0 := (ne_zero (h 0 (by omega))).1
  obtain ⟨c1, a1, b1⟩ := tri_ang (h i (by omega)) hx
  obtain ⟨c2, a2, b2⟩ := tri_ang (h j hj) hx'
  obtain ⟨n1, e1⟩ := turned_spec h h0 (i := i) (by omega)
  obtain ⟨n2, e2⟩ := turned_spec h h0 (i := j) (by omega)
  have f1 := turn n1 x; nth_rewrite 3 [e1] at f1
  have f2 := turn n2 x; nth_rewrite 3 [e2] at f2
  have hxn := norm_pos_iff.2 (ne_zero c1).2
  have m0 : 0 ≤ turned p i := by simpa [turned] using turned_mono h (Nat.zero_le i) (by omega)
  have m1 := turned_mono h (i := i + 1) (j := j) (by omega) (by omega)
  have m2 := turned_mono h (i := j + 1) (j := n) (by omega) (by omega)
  rw [turned_succ] at m1 m2
  have k0 := norm_pos_iff.2 h0; have k1 := norm_pos_iff.2 n1; have k2 := norm_pos_iff.2 n2
  have := exp_inj (a := ‖x‖ / ‖p i‖ * (‖p i‖ / ‖p 0‖)) (b := ‖x‖ / ‖p j‖ * (‖p j‖ / ‖p 0‖))
    (x := turned p i + ang (p i) x) (y := turned p j + ang (p j) x) (by positivity) (by positivity) (by
      apply mul_right_cancel₀ h0
      push_cast at f1 f2 ⊢; rw [add_mul, Complex.exp_add, add_mul, Complex.exp_add]
      linear_combination f2 - f1) (abs_lt.2 ⟨by linarith, by linarith⟩)
  linarith

lemma tri_subset {K : Set ℂ} (hK : Convex ℝ K) (h0 : (0 : ℂ) ∈ K) {a b : ℂ} (ha : a ∈ K) (hb : b ∈ K) :
    tri a b ⊆ K := by
  rintro x ⟨s, t, hs, ht, hst, rfl⟩
  have := hK.sum_mem (t := Finset.univ) (w := ![s, t, 1 - s - t]) (z := ![a, b, 0])
    (by intro i _; fin_cases i <;> simp <;> linarith) (by simp [Fin.sum_univ_three])
    (by intro i _; fin_cases i <;> simp [ha, hb, h0])
  simpa [Fin.sum_univ_three] using this

/-- **Lemma 1.** A convex set that holds the origin and the points of a list that winds once has at least the list's area. -/
theorem area_le {K : Set ℂ} (hK : Convex ℝ K) (h0 : (0 : ℂ) ∈ K) (hp : ∀ i ≤ n, p i ∈ K)
    (h : ∀ i < n, 0 < cr (p i) (p (i + 1))) (hw : turned p n ≤ 2 * Real.pi) :
    ENNReal.ofReal ((∑ i ∈ Finset.range n, cr (p i) (p (i + 1))) / 2) ≤ volume K := by
  calc ENNReal.ofReal ((∑ i ∈ Finset.range n, cr (p i) (p (i + 1))) / 2)
      = ∑ i ∈ Finset.range n, volume (tri (p i) (p (i + 1))) := by
        rw [Finset.sum_div, ENNReal.ofReal_sum_of_nonneg]
        · exact Finset.sum_congr rfl fun i hi ↦ (volume_tri (h i (Finset.mem_range.1 hi))).symm
        · intro i hi; linarith [h i (Finset.mem_range.1 hi)]
    _ = volume (⋃ i ∈ Finset.range n, tri (p i) (p (i + 1))) := by
        rw [measure_biUnion_finset]
        · intro i hi j hj hij
          have hi := Finset.mem_range.1 (Finset.mem_coe.1 hi); have hj := Finset.mem_range.1 (Finset.mem_coe.1 hj)
          rcases lt_or_gt_of_ne hij with g | g
          · exact tri_disjoint h hw g hj
          · exact (tri_disjoint h hw g hi).symm
        · intro i hi; exact measurableSet_tri (h i (Finset.mem_range.1 hi))
    _ ≤ volume K := by
        refine measure_mono (iUnion₂_subset fun i hi ↦ ?_)
        have hi := Finset.mem_range.1 hi
        exact tri_subset hK h0 (hp i hi.le) (hp (i + 1) hi)

/-- The angle from the positive x axis, from 0 up to a full turn. -/
noncomputable def th (z : ℂ) : ℝ := arg z + if z.im < 0 then 2 * Real.pi else 0

lemma ang_th {p q : ℂ} (h : 0 < cr p q) :
    ang p q = th q - th p + if p.im < 0 ∧ 0 ≤ q.im then 2 * Real.pi else 0 := by
  obtain ⟨hp, hq⟩ := ne_zero h
  have e := turn hp q
  have ep := Complex.norm_mul_exp_arg_mul_I p
  have eq := Complex.norm_mul_exp_arg_mul_I q
  have np := norm_pos_iff.2 hp; have nq := norm_pos_iff.2 hq
  have a := ang_mem h
  have p1 := neg_pi_lt_arg p; have p2 := arg_le_pi p
  have q1 := neg_pi_lt_arg q; have q2 := arg_le_pi q
  have key : ∀ m : ℤ, |ang p q + arg p - (arg q + m * (2 * Real.pi))| < 2 * Real.pi →
      ang p q + arg p = arg q + m * (2 * Real.pi) := fun m hm ↦ by
    refine exp_inj (a := ‖q‖ / ‖p‖ * ‖p‖) (b := ‖q‖) (by positivity) nq ?_ hm
    have : exp (((arg q + m * (2 * Real.pi) : ℝ) : ℂ) * I) = exp (arg q * I) :=
      Complex.exp_eq_exp_iff_exists_int.2 ⟨m, by push_cast; ring⟩
    rw [this, eq]; push_cast at e ⊢; rw [add_mul, Complex.exp_add]
    linear_combination -e + (‖q‖ / ‖p‖ * exp (ang p q * I) : ℂ) * ep
  unfold th
  rcases lt_or_ge p.im 0 with hpi | hpi <;> rcases lt_or_ge q.im 0 with hqi | hqi
  · have := arg_neg_iff.2 hpi; have := arg_neg_iff.2 hqi
    have := key 0 (abs_lt.2 ⟨by push_cast; linarith, by push_cast; linarith⟩)
    simp [hpi, hqi, not_le.2 hqi] at this ⊢; linarith
  · have := arg_neg_iff.2 hpi; have := arg_nonneg_iff.2 hqi
    have := key 0 (abs_lt.2 ⟨by push_cast; linarith, by push_cast; linarith⟩)
    simp [hpi, hqi, not_lt.2 hqi] at this ⊢; linarith
  · have := arg_nonneg_iff.2 hpi; have := arg_neg_iff.2 hqi
    have := key 1 (abs_lt.2 ⟨by push_cast; linarith, by push_cast; linarith⟩)
    simp [hqi, not_lt.2 hpi, not_le.2 hqi] at this ⊢; linarith
  · have := arg_nonneg_iff.2 hpi; have := arg_nonneg_iff.2 hqi
    have := key 0 (abs_lt.2 ⟨by push_cast; linarith, by push_cast; linarith⟩)
    simp [not_lt.2 hpi, not_lt.2 hqi] at this ⊢; linarith

/-- How many steps go up through the x axis. -/
noncomputable def ups (p : ℕ → ℂ) (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, if (p i).im < 0 ∧ 0 ≤ (p (i + 1)).im then 1 else 0

lemma turned_eq (h : ∀ i < n, 0 < cr (p i) (p (i + 1))) (hn : p n = p 0) :
    turned p n = ups p n * (2 * Real.pi) := by
  have : ∀ m ≤ n, turned p m = th (p m) - th (p 0) + ups p m * (2 * Real.pi) := by
    intro m
    induction m with
    | zero => intro _; simp [turned, ups]
    | succ m ih =>
      intro hm
      rw [turned_succ, ih (by omega), ang_th (h m (by omega)), ups, ups, Finset.sum_range_succ]
      split_ifs <;> push_cast <;> ring
  rw [this n le_rfl, hn]; ring

/-- A list that turns the right way all over a connected set, and winds at most once at one place of it, does so everywhere. -/
theorem turned_le {Z : Type*} [TopologicalSpace Z] {S : Set Z} (hS : IsPreconnected S) {P : Z → ℕ → ℂ}
    (hc : ∀ i ≤ n, ContinuousOn (fun z ↦ P z i) S) (h : ∀ z ∈ S, ∀ i < n, 0 < cr (P z i) (P z (i + 1)))
    (hn : ∀ z ∈ S, P z n = P z 0) {z₀ : Z} (h₀ : z₀ ∈ S) (hu : ups (P z₀) n ≤ 1) {z : Z} (hz : z ∈ S) :
    turned (P z) n ≤ 2 * Real.pi := by
  have hf : ContinuousOn (fun z ↦ turned (P z) n) S := by
    refine continuousOn_finsetSum _ fun i hi ↦ ?_
    have hi := Finset.mem_range.1 hi
    intro y hy
    have hpos := h y hy i hi
    have hd : ContinuousWithinAt (fun z ↦ P z (i + 1) / P z i) S y :=
      (hc (i + 1) hi y hy).div (hc i hi.le y hy) (ne_zero hpos).1
    exact ContinuousAt.comp_continuousWithinAt (g := arg) (f := fun z ↦ P z (i + 1) / P z i)
      (Complex.continuousAt_arg (Or.inr (div_im_pos hpos).ne')) hd
  by_contra hlt
  push Not at hlt
  have e₀ := turned_eq (h z₀ h₀) (hn z₀ h₀)
  have e := turned_eq (h z hz) (hn z hz)
  have hpi := Real.pi_pos
  have h1 : (ups (P z₀) n : ℝ) ≤ 1 := by exact_mod_cast hu
  have h2 : 2 ≤ ups (P z) n := by
    by_contra hh
    have : (ups (P z) n : ℝ) ≤ 1 := by exact_mod_cast (by omega : ups (P z) n ≤ 1)
    rw [e] at hlt; nlinarith
  have h2' : (2 : ℝ) ≤ ups (P z) n := by exact_mod_cast h2
  obtain ⟨y, hy, hy'⟩ := hS.intermediate_value h₀ hz hf
    (show 3 * Real.pi ∈ Icc (turned (P z₀) n) (turned (P z) n) from ⟨by rw [e₀]; nlinarith, by rw [e]; nlinarith⟩)
  have e' : turned (P y) n = 3 * Real.pi := hy'
  rw [turned_eq (h y hy) (hn y hy)] at e'
  have : (2 * ups (P y) n : ℝ) = 3 := by
    apply mul_right_cancel₀ hpi.ne'; linarith
  have : 2 * ups (P y) n = 3 := by exact_mod_cast this
  omega

#print axioms area_le
#print axioms turned_le
end Worm
