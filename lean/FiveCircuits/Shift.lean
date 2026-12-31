module

public import TwoCuts.Support

@[expose] public section

/-! When a set can be shifted into a hexagon with two pairs of parallel sides and two cut corners whose cuts are not parallel: five relations beside the width of the first strip (`docs/0012` §4, Lemma 1). -/
open Set SmallCover TwoCuts
namespace FiveCircuits

/-- A point (a, b) of a box, below one falling line and above another that falls more steeply. -/
lemma box_lines {a₁ a₂ b₁ b₂ α₁ β₁ α₂ β₂ C D : ℝ} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) (p2 : 0 < α₂) (q2 : 0 < β₂)
    (h1 : α₁ * a₁ + β₁ * b₁ ≤ C) (h2 : D ≤ α₂ * a₂ + β₂ * b₂)
    (h3 : (α₂ * β₁ - α₁ * β₂) * b₁ + α₁ * D ≤ α₂ * C) (h4 : β₁ * D ≤ (α₂ * β₁ - α₁ * β₂) * a₂ + β₂ * C) :
    ∃ a ∈ Icc a₁ a₂, ∃ b ∈ Icc b₁ b₂, α₁ * a + β₁ * b ≤ C ∧ D ≤ α₂ * a + β₂ * b := by
  rcases le_total D (α₂ * a₂ + β₂ * b₁) with h | h
  · rcases le_total D (α₂ * a₁ + β₂ * b₁) with g | g
    · exact ⟨a₁, ⟨le_rfl, ha⟩, b₁, ⟨le_rfl, hb⟩, h1, g⟩
    · have e : α₂ * ((D - β₂ * b₁) / α₂) = D - β₂ * b₁ := by field_simp
      refine ⟨(D - β₂ * b₁) / α₂, ⟨?_, ?_⟩, b₁, ⟨le_rfl, hb⟩, ?_, by linarith⟩
      · rw [le_div_iff₀ p2]; linarith
      · rw [div_le_iff₀ p2]; linarith
      · refine le_of_mul_le_mul_left (a := α₂) ?_ p2
        have : α₂ * (α₁ * ((D - β₂ * b₁) / α₂) + β₁ * b₁) = α₁ * (D - β₂ * b₁) + α₂ * β₁ * b₁ := by rw [mul_add, mul_left_comm, e]; ring
        rw [this]; linarith
  · have e : β₂ * ((D - α₂ * a₂) / β₂) = D - α₂ * a₂ := by field_simp
    refine ⟨a₂, ⟨ha, le_rfl⟩, (D - α₂ * a₂) / β₂, ⟨?_, ?_⟩, ?_, by linarith⟩
    · rw [le_div_iff₀ q2]; linarith
    · rw [div_le_iff₀ q2]; linarith
    · refine le_of_mul_le_mul_left (a := β₂) ?_ q2
      have : β₂ * (α₁ * a₂ + β₁ * ((D - α₂ * a₂) / β₂)) = β₂ * α₁ * a₂ + β₁ * (D - α₂ * a₂) := by rw [mul_add, mul_left_comm β₂ β₁, e]; ring
      rw [this]; linarith

/-- The strips are at the angles x and t, the first cut at p and the second at r. If the first strip is wide enough and none of the five circuits is broken, some shift takes `K` into the hexagon. -/
theorem shift_five {K : Set ℂ} (hK : IsCompact K) {x t p r α₁ β₁ α₂ β₂ w₁ w₂ c d : ℝ} (hx : Real.sin (t - x) ≠ 0)
    (hp : e p = α₁ • e x + β₁ • e t) (hr : e r = α₂ • e x + β₂ • e t) (p2 : 0 < α₂) (q2 : 0 < β₂)
    (hW : supp K (e x) + supp K (e (x + Real.pi)) ≤ w₁)
    (c1 : supp K (e t) + supp K (e (t + Real.pi)) ≤ w₂)
    (c2 : supp K (e p) + α₁ * supp K (e (x + Real.pi)) + β₁ * supp K (e (t + Real.pi)) ≤ c)
    (c3 : supp K (e (r + Real.pi)) + α₂ * supp K (e x) + β₂ * supp K (e t) ≤ α₂ * w₁ + β₂ * w₂ - d)
    (c4 : (α₂ * β₁ - α₁ * β₂) * supp K (e (t + Real.pi)) + α₁ * supp K (e (r + Real.pi)) + α₂ * supp K (e p) ≤ α₂ * c - α₁ * d)
    (c5 : (α₂ * β₁ - α₁ * β₂) * supp K (e x) + β₁ * supp K (e (r + Real.pi)) + β₂ * supp K (e p) ≤ (α₂ * β₁ - α₁ * β₂) * w₁ + β₂ * c - β₁ * d) :
    ∃ v : ℂ, ∀ y ∈ K, dot (e x) (y + v) ∈ Icc 0 w₁ ∧ dot (e t) (y + v) ∈ Icc 0 w₂ ∧ dot (e p) (y + v) ≤ c ∧ d ≤ dot (e r) (y + v) := by
  obtain ⟨a, ha, b, hb, hc, hd⟩ := box_lines (a₁ := supp K (e (x + Real.pi))) (a₂ := w₁ - supp K (e x)) (b₁ := supp K (e (t + Real.pi))) (b₂ := w₂ - supp K (e t))
    (α₁ := α₁) (β₁ := β₁) (α₂ := α₂) (β₂ := β₂) (C := c - supp K (e p)) (D := d + supp K (e (r + Real.pi)))
    (by linarith) (by linarith) p2 q2 (by linarith) (by linarith) (by linarith) (by linarith)
  have hD : Real.cos x * Real.sin t - Real.sin x * Real.cos t ≠ 0 := by rw [Real.sin_sub] at hx; intro h; apply hx; linarith
  let v : ℂ := ⟨(a * Real.sin t - b * Real.sin x) / (Real.cos x * Real.sin t - Real.sin x * Real.cos t), (b * Real.cos x - a * Real.cos t) / (Real.cos x * Real.sin t - Real.sin x * Real.cos t)⟩
  have vx : dot (e x) v = a := by
    rw [show dot (e x) v = a * (Real.cos x * Real.sin t - Real.sin x * Real.cos t) / (Real.cos x * Real.sin t - Real.sin x * Real.cos t) by simp only [dot, e, v]; ring, mul_div_cancel_right₀ _ hD]
  have vt : dot (e t) v = b := by
    rw [show dot (e t) v = b * (Real.cos x * Real.sin t - Real.sin x * Real.cos t) / (Real.cos x * Real.sin t - Real.sin x * Real.cos t) by simp only [dot, e, v]; ring, mul_div_cancel_right₀ _ hD]
  have vp : dot (e p) v = α₁ * a + β₁ * b := by rw [hp, add_dot, smul_dot, smul_dot, vx, vt]
  have vr : dot (e r) v = α₂ * a + β₂ * b := by rw [hr, add_dot, smul_dot, smul_dot, vx, vt]
  have dadd : ∀ n y : ℂ, dot n (y + v) = dot n y + dot n v := by intro n y; simp only [dot, Complex.add_re, Complex.add_im]; ring
  refine ⟨v, fun y hy ↦ ?_⟩
  have up := fun s ↦ dot_le_supp hK hy (e s)
  have dn : ∀ s, - dot (e s) y ≤ supp K (e (s + Real.pi)) := fun s ↦ by
    have h : dot (e (s + Real.pi)) y = - dot (e s) y := by
      simp only [dot, e, Real.cos_add_pi, Real.sin_add_pi]; ring
    rw [← h]; exact up _
  rw [dadd, dadd, dadd, dadd, vx, vt, vp, vr]
  have := up x; have := up t; have := up p; have := dn x; have := dn t; have := dn r
  exact ⟨⟨by linarith [ha.1], by linarith [ha.2]⟩, ⟨by linarith [hb.1], by linarith [hb.2]⟩, by linarith, by linarith⟩

end FiveCircuits
