module
public import Mathlib.Analysis.Convex.Radon
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FieldSimp
public import Plane

@[expose] public section
/-! S2: when a turned curve can be shifted into the pentagon (Lemma 1 of `spikes/0005-cover-loop/ARGUMENT.md`), by Helly's theorem. -/
open Set Finset
namespace Cover

/-- The outward normals of the pentagon. -/
def nx : Fin 5 → ℤ := ![3068, -1548, -3861, -1028, 1451]
def ny : Fin 5 → ℤ := ![2714, 3792, 1367, -3965, -3830]
noncomputable def nrm (j : Fin 5) : ℂ := ⟨nx j, ny j⟩
def crs (i j : Fin 5) : ℤ := nx i * ny j - ny i * nx j

/-- Three half planes with a direction that leads away from all of them have a common point. -/
lemma meet_away (i j k : Fin 5) (b : Fin 5 → ℝ) (p q : ℤ) (hi : p * nx i + q * ny i < 0) (hj : p * nx j + q * ny j < 0)
    (hk : p * nx k + q * ny k < 0) : ∃ t : ℂ, dot (nrm i) t ≤ b i ∧ dot (nrm j) t ≤ b j ∧ dot (nrm k) t ≤ b k := by
  let M := |b i| + |b j| + |b k|
  have a1 := neg_abs_le (b i); have a2 := neg_abs_le (b j); have a3 := neg_abs_le (b k)
  have b1 := abs_nonneg (b i); have b2 := abs_nonneg (b j); have b3 := abs_nonneg (b k)
  have M0 : 0 ≤ M := by positivity
  have key : ∀ l : Fin 5, p * nx l + q * ny l < 0 → dot (nrm l) ⟨M * p, M * q⟩ ≤ - M := by
    intro l hl
    have h : ((p * nx l + q * ny l : ℤ) : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hl
    push_cast at h; simp only [dot, nrm]; nlinarith
  exact ⟨⟨M * p, M * q⟩, (key i hi).trans (by simp only [M]; linarith), (key j hj).trans (by simp only [M]; linarith),
    (key k hk).trans (by simp only [M]; linarith)⟩

/-- Three half planes round a point have a common point if the relation of their normals allows it. -/
lemma meet_round (i j k : Fin 5) (b : Fin 5 → ℝ) (hij : 0 < crs i j) (h : 0 ≤ crs j k * b i + crs k i * b j + crs i j * b k) :
    ∃ t : ℂ, dot (nrm i) t ≤ b i ∧ dot (nrm j) t ≤ b j ∧ dot (nrm k) t ≤ b k := by
  have d : (0:ℝ) < crs i j := by exact_mod_cast hij
  have e : (crs i j : ℝ) = nx i * ny j - ny i * nx j := by simp [crs]
  have e1 : (crs j k : ℝ) = nx j * ny k - ny j * nx k := by simp [crs]
  have e2 : (crs k i : ℝ) = nx k * ny i - ny k * nx i := by simp [crs]
  rw [e1, e2] at h
  generalize (crs i j : ℝ) = D at *
  have at_ : ∀ l : Fin 5, dot (nrm l) ⟨(b i * ny j - b j * ny i) / D, (nx i * b j - nx j * b i) / D⟩
      = (nx l * (b i * ny j - b j * ny i) + ny l * (nx i * b j - nx j * b i)) / D := by
    intro l; simp only [dot, nrm]; ring
  refine ⟨⟨(b i * ny j - b j * ny i) / D, (nx i * b j - nx j * b i) / D⟩, ?_, ?_, ?_⟩ <;> rw [at_, div_le_iff₀ d]
  · refine le_of_eq ?_; linear_combination (-b i) * e
  · refine le_of_eq ?_; linear_combination (-b j) * e
  · linarith

/-- The four relations of the pentagon: three edges, with the cross products of the other two as weights. -/
def rel : Fin 4 → Fin 5 × Fin 5 × Fin 5 := ![(0, 1, 3), (0, 1, 4), (0, 2, 3), (0, 2, 4)]
def Holds (b : Fin 5 → ℝ) (r : Fin 4) : Prop :=
  0 ≤ crs (rel r).2.1 (rel r).2.2 * b (rel r).1 + crs (rel r).2.2 (rel r).1 * b (rel r).2.1 + crs (rel r).1 (rel r).2.1 * b (rel r).2.2

/-- Lemma 1. If all four relations allow it, the five half planes have a common point. -/
theorem shift_exists (b : Fin 5 → ℝ) (h : ∀ r, Holds b r) : ∃ t : ℂ, ∀ j, dot (nrm j) t ≤ b j := by
  have three : ∀ i j k : Fin 5, i < j → j < k → ∃ t : ℂ, dot (nrm i) t ≤ b i ∧ dot (nrm j) t ≤ b j ∧ dot (nrm k) t ≤ b k := by
    have t012 := meet_away 0 1 2 b (0) (-1) (by decide) (by decide) (by decide)
    have t013 := meet_round 0 1 3 b (by decide) (h 0)
    have t014 := meet_round 0 1 4 b (by decide) (h 1)
    have t023 := meet_round 0 2 3 b (by decide) (h 2)
    have t024 := meet_round 0 2 4 b (by decide) (h 3)
    have t034 := meet_away 0 3 4 b (-1) (1) (by decide) (by decide) (by decide)
    have t123 := meet_away 1 2 3 b (1) (0) (by decide) (by decide) (by decide)
    have t124 := meet_away 1 2 4 b (5) (2) (by decide) (by decide) (by decide)
    have t134 := meet_away 1 3 4 b (5) (2) (by decide) (by decide) (by decide)
    have t234 := meet_away 2 3 4 b (1) (1) (by decide) (by decide) (by decide)
    intro i j k hij hjk
    fin_cases i <;> fin_cases j <;> first | (exfalso; revert hij; decide) | (fin_cases k <;> first | (exfalso; revert hjk; decide) | assumption)
  have conv : ∀ j ∈ (univ : Finset (Fin 5)), Convex ℝ {t : ℂ | dot (nrm j) t ≤ b j} := by
    intro j _ x hx y hy s t hs ht hst
    simp only [Set.mem_ofPred_eq, dot, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im] at *
    have : b j = s * b j + t * b j := by rw [← add_mul, hst, one_mul]
    rw [this]; nlinarith [mul_le_mul_of_nonneg_left hx hs, mul_le_mul_of_nonneg_left hy ht]
  obtain ⟨t, ht⟩ := Convex.helly_theorem (𝕜 := ℝ) (s := univ) (F := fun j ↦ {t : ℂ | dot (nrm j) t ≤ b j})
    (by simp [Complex.finrank_real_complex]) conv (by
      intro I _ hI
      rw [Complex.finrank_real_complex] at hI
      let g := I.orderEmbOfFin hI
      obtain ⟨t, h0, h1, h2⟩ := three (g 0) (g 1) (g 2) (g.strictMono (by decide)) (g.strictMono (by decide))
      refine ⟨t, Set.mem_iInter₂.2 fun j hj ↦ ?_⟩
      have : j ∈ Set.range g := by rw [Finset.range_orderEmbOfFin]; exact hj
      obtain ⟨l, rfl⟩ := this
      fin_cases l
      · exact h0
      · exact h1
      · exact h2)
  exact ⟨t, fun j ↦ by simpa using Set.mem_iInter₂.1 ht j (Finset.mem_univ j)⟩

end Cover
#print axioms Cover.shift_exists
