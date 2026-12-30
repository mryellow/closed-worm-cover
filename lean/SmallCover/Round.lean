module

public import SmallCover.Plane
public import Mathlib.Topology.EMetricSpace.BoundedVariation

@[expose] public section

/-! Step 2 of Lemma 2 of `docs/0008` §5: once round, the outermost point moves along a direction by at most twice the width. -/

open Set Finset
namespace SmallCover

/-- `p` picks an outermost point in every direction. -/
def Outer (p : ℝ → ℂ) : Prop := ∀ s t, dot (e s) (p t) ≤ dot (e s) (p s)

lemma Outer.antitone {p : ℝ → ℂ} (hp : Outer p) (φ : ℝ) :
    AntitoneOn (fun t ↦ dot (e φ) (p t)) (Icc φ (φ + Real.pi)) := by
  intro s hs t ht hst
  simp only [Set.mem_Icc] at hs ht
  rcases eq_or_lt_of_le hs.1 with h | h
  · subst h; exact hp _ _
  rcases eq_or_lt_of_le hst with h' | h'
  · subst h'; exact le_rfl
  have hB : 0 < Real.sin (t - s) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hA : 0 ≤ Real.sin (t - φ) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hC : 0 ≤ Real.sin (s - φ) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have key : ∀ x, Real.sin (t - φ) * dot (e s) x = Real.sin (t - s) * dot (e φ) x + Real.sin (s - φ) * dot (e t) x := by
    intro x
    have h1 : Real.sin (t - φ) * Real.cos s = Real.sin (t - s) * Real.cos φ + Real.sin (s - φ) * Real.cos t := by
      simp only [Real.sin_sub]; ring
    have h2 : Real.sin (t - φ) * Real.sin s = Real.sin (t - s) * Real.sin φ + Real.sin (s - φ) * Real.sin t := by
      simp only [Real.sin_sub]; ring
    simp only [dot, e]; linear_combination x.re * h1 + x.im * h2
  have h1 := mul_le_mul_of_nonneg_left (hp s t) hA
  have h2 := mul_le_mul_of_nonneg_left (hp t s) hC
  rw [key, key] at h1
  exact le_of_mul_le_mul_left (by linarith) hB

lemma e_add_pi (s : ℝ) : e (s + Real.pi) = - e s := by apply Complex.ext <;> simp [e]
lemma e_sub_pi (s : ℝ) : e (s - Real.pi) = - e s := by apply Complex.ext <;> simp [e]
lemma neg_dot (a b : ℂ) : dot (-a) b = - dot a b := by simp [dot]; ring

lemma Outer.monotone {p : ℝ → ℂ} (hp : Outer p) (φ : ℝ) :
    MonotoneOn (fun t ↦ dot (e φ) (p t)) (Icc (φ - Real.pi) φ) := by
  have h := hp.antitone (φ - Real.pi)
  rw [sub_add_cancel] at h
  intro s hs t ht hst
  have := h hs ht hst
  simp only [e_sub_pi, neg_dot] at this ⊢; linarith

lemma var_mono {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (h : MonotoneOn f (Icc a b)) :
    eVariationOn f (Icc a b) ≤ ENNReal.ofReal (f b - f a) := by
  have := (h.eVariationOn_eq (left_mem_Icc.2 hab) (right_mem_Icc.2 hab)).le; rwa [Set.inter_self] at this

lemma var_anti {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (h : AntitoneOn f (Icc a b)) :
    eVariationOn f (Icc a b) ≤ ENNReal.ofReal (f a - f b) := by
  have h' : MonotoneOn (fun x ↦ - f x) (Icc a b) := h.neg
  have := var_mono hab h'
  have e1 : eVariationOn (fun x ↦ - f x) (Icc a b) = eVariationOn f (Icc a b) := by
    simp only [eVariationOn, edist_neg_neg]
  rw [e1] at this; convert this using 2; ring

lemma var_split (f : ℝ → ℝ) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    eVariationOn f (Icc a c) = eVariationOn f (Icc a b) + eVariationOn f (Icc b c) := by
  have := eVariationOn.Icc_add_Icc f (s := univ) hab hbc (mem_univ b)
  simpa using this.symm

/-- Step 2: once round, the outermost point moves along `u` by at most twice the width. -/
lemma once_round {p : ℝ → ℂ} (hp : Outer p) (per : ∀ s, p (s + 2 * Real.pi) = p s) (x φ : ℝ) :
    ∃ y z, dot (e φ) (p z) ≤ dot (e φ) (p y) ∧ eVariationOn (fun t ↦ dot (e φ) (p t)) (Icc x (x + 2 * Real.pi)) ≤
      ENNReal.ofReal (2 * (dot (e φ) (p y) - dot (e φ) (p z))) := by
  have hpi := Real.pi_pos
  obtain ⟨m, hm, -⟩ := existsUnique_add_zsmul_mem_Ico (show (0:ℝ) < 2 * Real.pi by positivity) φ x
  set ψ := φ + m • (2 * Real.pi) with hψ
  have eψ : e φ = e ψ := by
    rw [hψ, zsmul_eq_mul]; simp only [e]; rw [Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
  rw [eψ]
  set f := fun t ↦ dot (e ψ) (p t) with hf
  have fper : f (x + 2 * Real.pi) = f x := by simp only [hf, per]
  have hA := hp.antitone ψ
  have hM := hp.monotone ψ
  rcases le_total (x + Real.pi) ψ with h | h
  · refine ⟨ψ, ψ - Real.pi, hp ψ _, ?_⟩
    have hA' : AntitoneOn f (Icc x (ψ - Real.pi)) := by
      have := hp.antitone (ψ - 2 * Real.pi)
      have e2 : e (ψ - 2 * Real.pi) = e ψ := by rw [← e_period, sub_add_cancel]
      rw [e2] at this
      exact this.mono (Icc_subset_Icc (by linarith [hm.2]) (by linarith))
    rw [var_split f (show x ≤ ψ by linarith [hm.1]) hm.2.le, var_split f (show x ≤ ψ - Real.pi by linarith) (by linarith)]
    have a1 := var_anti (by linarith) hA'
    have a2 := var_mono (by linarith) hM
    have a3 := var_anti hm.2.le (hA.mono (Icc_subset_Icc le_rfl (by linarith)))
    refine (add_le_add (add_le_add a1 a2) a3).trans ?_
    have b1 : f (ψ - Real.pi) ≤ f x := hA' (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith)) (by linarith)
    have b2 : f (ψ - Real.pi) ≤ f ψ := hp ψ _
    have b3 : f (x + 2 * Real.pi) ≤ f ψ := hp ψ _
    rw [← ENNReal.ofReal_add (by linarith) (by linarith), ← ENNReal.ofReal_add (by linarith) (by linarith)]
    apply ENNReal.ofReal_le_ofReal; change _ ≤ 2 * (f ψ - f (ψ - Real.pi)); linarith
  · refine ⟨ψ, ψ + Real.pi, hp ψ _, ?_⟩
    have hM' : MonotoneOn f (Icc (ψ + Real.pi) (x + 2 * Real.pi)) := by
      have := hp.monotone (ψ + 2 * Real.pi)
      rw [e_period] at this
      exact this.mono (Icc_subset_Icc (by linarith) (by linarith [hm.1]))
    rw [var_split f hm.1 hm.2.le, var_split f (show ψ ≤ ψ + Real.pi by linarith) (show ψ + Real.pi ≤ x + 2 * Real.pi by linarith)]
    have a1 := var_mono hm.1 (hM.mono (Icc_subset_Icc (by linarith) le_rfl))
    have a2 := var_anti (by linarith) hA
    have a3 := var_mono (by linarith) hM'
    refine (add_le_add a1 (add_le_add a2 a3)).trans ?_
    have b1 : f x ≤ f ψ := hp ψ _
    have b2 : f (ψ + Real.pi) ≤ f ψ := hp ψ _
    have b3 : f (ψ + Real.pi) ≤ f (x + 2 * Real.pi) := hM' (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith)) (by linarith)
    rw [← ENNReal.ofReal_add (by linarith) (by linarith), ← ENNReal.ofReal_add (by linarith) (by linarith)]
    apply ENNReal.ofReal_le_ofReal; change _ ≤ 2 * (f ψ - f (ψ + Real.pi)); linarith


end SmallCover
