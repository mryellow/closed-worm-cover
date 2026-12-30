module

public import TwoCuts.Support

@[expose] public section

/-! When a set can be shifted into the hexagon: three strips, of which the third normal is a combination of the other two. -/
open Set SmallCover
namespace TwoCuts

lemma strips {a₁ a₂ b₁ b₂ c₁ c₂ α β : ℝ} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) (hc : c₁ ≤ c₂) (h1 : α * a₁ + β * b₁ ≤ c₂) (h2 : c₁ ≤ α * a₂ + β * b₂) :
    ∃ p ∈ Icc a₁ a₂, ∃ q ∈ Icc b₁ b₂, α * p + β * q ∈ Icc c₁ c₂ := by
  rcases le_total c₁ (α * a₁ + β * b₁) with h | h
  · exact ⟨a₁, ⟨le_rfl, ha⟩, b₁, ⟨le_rfl, hb⟩, h, h1⟩
  have cont : ContinuousOn (fun s : ℝ ↦ α * (a₁ + s * (a₂ - a₁)) + β * (b₁ + s * (b₂ - b₁))) (Icc 0 1) := by fun_prop
  obtain ⟨s, hs, e⟩ := intermediate_value_Icc zero_le_one cont (show c₁ ∈ Icc _ _ by constructor <;> simp <;> linarith)
  refine ⟨a₁ + s * (a₂ - a₁), ⟨?_, ?_⟩, b₁ + s * (b₂ - b₁), ⟨?_, ?_⟩, ?_⟩
  · nlinarith [hs.1]
  · nlinarith [hs.2]
  · nlinarith [hs.1]
  · nlinarith [hs.2]
  · simp only at e; rw [e]; exact ⟨le_rfl, hc⟩

/-- The normals are at the angles x, t and p. If none of the five obstructions holds, some shift takes `K` into the three strips. -/
theorem shift_exists {K : Set ℂ} (hK : IsCompact K) {x t p α β w₁ w₂ lo hi : ℝ} (hx : Real.sin (t - x) ≠ 0) (hp : e p = α • e x + β • e t)
    (hW : supp K (e x) + supp K (e (x + Real.pi)) ≤ w₁) (hH : supp K (e t) + supp K (e (t + Real.pi)) ≤ w₂) (hV : supp K (e p) + supp K (e (p + Real.pi)) ≤ hi - lo)
    (h1 : supp K (e p) + α * supp K (e (x + Real.pi)) + β * supp K (e (t + Real.pi)) ≤ hi)
    (h2 : supp K (e (p + Real.pi)) + α * supp K (e x) + β * supp K (e t) ≤ α * w₁ + β * w₂ - lo) :
    ∃ v : ℂ, ∀ y ∈ K, dot (e x) (y + v) ∈ Icc 0 w₁ ∧ dot (e t) (y + v) ∈ Icc 0 w₂ ∧ dot (e p) (y + v) ∈ Icc lo hi := by
  obtain ⟨a, ha, b, hb, hc⟩ := strips (α := α) (β := β) (a₁ := supp K (e (x + Real.pi))) (a₂ := w₁ - supp K (e x)) (b₁ := supp K (e (t + Real.pi))) (b₂ := w₂ - supp K (e t))
    (c₁ := lo + supp K (e (p + Real.pi))) (c₂ := hi - supp K (e p)) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  have hD : Real.cos x * Real.sin t - Real.sin x * Real.cos t ≠ 0 := by rw [Real.sin_sub] at hx; intro h; apply hx; linarith
  let v : ℂ := ⟨(a * Real.sin t - b * Real.sin x) / (Real.cos x * Real.sin t - Real.sin x * Real.cos t), (b * Real.cos x - a * Real.cos t) / (Real.cos x * Real.sin t - Real.sin x * Real.cos t)⟩
  have vx : dot (e x) v = a := by
    rw [show dot (e x) v = a * (Real.cos x * Real.sin t - Real.sin x * Real.cos t) / (Real.cos x * Real.sin t - Real.sin x * Real.cos t) by simp only [dot, e, v]; ring, mul_div_cancel_right₀ _ hD]
  have vt : dot (e t) v = b := by
    rw [show dot (e t) v = b * (Real.cos x * Real.sin t - Real.sin x * Real.cos t) / (Real.cos x * Real.sin t - Real.sin x * Real.cos t) by simp only [dot, e, v]; ring, mul_div_cancel_right₀ _ hD]
  have vp : dot (e p) v = α * a + β * b := by rw [hp, add_dot, smul_dot, smul_dot, vx, vt]
  have dadd : ∀ n y : ℂ, dot n (y + v) = dot n y + dot n v := by intro n y; simp only [dot, Complex.add_re, Complex.add_im]; ring
  refine ⟨v, fun y hy ↦ ?_⟩
  have up := fun s ↦ dot_le_supp hK hy (e s)
  have dn : ∀ s, - dot (e s) y ≤ supp K (e (s + Real.pi)) := fun s ↦ by
    have h : dot (e (s + Real.pi)) y = - dot (e s) y := by rw [e_add_pi, neg_dot]
    rw [← h]; exact up _
  rw [dadd, dadd, dadd, vx, vt, vp]
  have := up x; have := up t; have := up p; have := dn x; have := dn t; have := dn p
  exact ⟨⟨by linarith [ha.1], by linarith [ha.2]⟩, ⟨by linarith [hb.1], by linarith [hb.2]⟩, ⟨by linarith [hc.1], by linarith [hc.2]⟩⟩

end TwoCuts
