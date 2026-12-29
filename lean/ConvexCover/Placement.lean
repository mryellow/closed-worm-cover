module

public import ConvexCover.Defs
public import ConvexCover.Curves
public import Mathlib.Analysis.Complex.Isometry
public import Mathlib.Analysis.Normed.Affine.MazurUlam
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

/-! A convex cover, moved without changing its area, holds the disc, the segment and the rectangle in a position given by five numbers. -/

open MeasureTheory Set ComplexConjugate

namespace ConvexCover

/-- The rectangle's corner with signs `e` and `f`. -/
noncomputable def corner (e f : ℝ) : ℂ := ⟨e * (90544 / 1048576), f * (171600 / 1048576)⟩

/-- `S` is convex and holds the disc about 0, the ends of the segment about `m`, and the corners of the rectangle turned by `c` about `t`. -/
structure Placed (S : Set ℂ) (m t c : ℂ) : Prop where
  convex : Convex ℝ S
  disc : Metric.closedBall 0 (1 / (2 * Real.pi)) ⊆ S
  right : m + 1 / 4 ∈ S
  left : m - 1 / 4 ∈ S
  rect : ∀ e f : ℝ, (e = 1 ∨ e = -1) → (f = 1 ∨ f = -1) → t + c * corner e f ∈ S

lemma exists_linear (g : ℂ ≃ᵢ ℂ) : ∃ L : ℂ ≃ₗᵢ[ℝ] ℂ, ∀ z, g z = g 0 + L z :=
  ⟨(g.trans (IsometryEquiv.addRight (-g 0))).toRealLinearIsometryEquivOfMapZero (by simp), fun z ↦ by simp⟩

lemma isometry_form (g : ℂ ≃ᵢ ℂ) : ∃ t c : ℂ, ‖c‖ = 1 ∧ ((∀ z, g z = t + c * z) ∨ ∀ z, g z = t + c * conj z) := by
  obtain ⟨L, e⟩ := exists_linear g
  obtain ⟨a, h | h⟩ := linear_isometry_complex L
  · exact ⟨g 0, a, by simp, Or.inl fun z ↦ by rw [e, h]; simp [rotation_apply]⟩
  · exact ⟨g 0, a, by simp, Or.inr fun z ↦ by rw [e, h]; simp [rotation_apply]⟩

lemma volume_preimage (L : ℂ ≃ₗᵢ[ℝ] ℂ) (S : Set ℂ) : volume (L ⁻¹' S) = volume S :=
  L.measurePreserving.measure_preimage_emb L.toHomeomorph.measurableEmbedding S

lemma convex_preimage (L : ℂ ≃ₗᵢ[ℝ] ℂ) {S : Set ℂ} (h : Convex ℝ S) : Convex ℝ (L ⁻¹' S) :=
  h.linear_preimage L.toLinearEquiv.toLinearMap

lemma ball_preimage (L : ℂ ≃ₗᵢ[ℝ] ℂ) {S : Set ℂ} {r : ℝ} (h : Metric.closedBall 0 r ⊆ S) : Metric.closedBall 0 r ⊆ L ⁻¹' S := by
  intro z hz; apply h; simpa using hz

/-- The move of a cover that brings a copy of the circle to 0. -/
lemma exists_centred {S : Set ℂ} (hS : IsConvexCover S) : ∃ S', IsConvexCover S' ∧ volume S' = volume S ∧
    Metric.closedBall 0 (1 / (2 * Real.pi)) ⊆ S' := by
  obtain ⟨hc, hS⟩ := hS
  obtain ⟨g, hg⟩ := hS circle ⟨circle_piece.1, by rw [circle_piece.2.2.1], circle_piece.2.2.2⟩
  obtain ⟨L, e₀⟩ := exists_linear g
  have e : ∀ z, g z = L z + g 0 := fun z ↦ by rw [e₀, add_comm]
  have e' : g ⁻¹' S = L ⁻¹' ((fun z ↦ z + g 0) ⁻¹' S) := by ext z; rw [mem_preimage, e z]; rfl
  have hc' : Convex ℝ (g ⁻¹' S) := by rw [e']; exact convex_preimage L (hc.translate_preimage_left _)
  refine ⟨g ⁻¹' S, ⟨hc', fun γ hγ ↦ ?_⟩, ?_, ?_⟩
  · obtain ⟨g', hg'⟩ := hS γ hγ
    refine ⟨g'.trans g.symm, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    simpa using hg' ⟨z, hz, rfl⟩
  · rw [e', volume_preimage, measure_preimage_add_right]
  · rw [← convexHull_sphere_eq_closedBall (0 : ℂ) (by positivity)]
    exact convexHull_min (sphere_subset.trans (image_subset_iff.1 hg)) hc'

lemma conj_four : conj (4 : ℂ) = 4 := by
  have : (4 : ℂ) = ((4 : ℝ) : ℂ) := by push_cast; rfl
  rw [this, Complex.conj_ofReal]

lemma conj_corner (e f : ℝ) : conj (corner e f) = corner e (-f) := by apply Complex.ext <;> simp [corner]
lemma neg_corner (e f : ℝ) : -corner e f = corner (-e) (-f) := by apply Complex.ext <;> simp [corner]
lemma sign_neg {e : ℝ} (h : e = 1 ∨ e = -1) : -e = 1 ∨ -e = -1 := by rcases h with rfl | rfl <;> simp

variable {S : Set ℂ} {m t c : ℂ}

/-- Turning by a unit number. -/
lemma Placed.neg_c (h : Placed S m t c) : Placed S m t (-c) :=
  ⟨h.convex, h.disc, h.right, h.left, fun e f he hf ↦ by
    have := h.rect (-e) (-f) (sign_neg he) (sign_neg hf); rwa [← neg_corner, mul_neg, ← neg_mul] at this⟩

lemma Placed.conj (h : Placed S m t c) : ∃ S', Placed S' (conj m) (conj t) (conj c) ∧ volume S' = volume S := by
  refine ⟨Complex.conjLIE ⁻¹' S, ⟨convex_preimage _ h.convex, ball_preimage _ h.disc, ?_, ?_, fun e f he hf ↦ ?_⟩, volume_preimage _ _⟩
  · simpa [conj_four] using h.right
  · simpa [conj_four] using h.left
  · have := h.rect e (-f) he (sign_neg hf); rw [← conj_corner] at this; simpa using this

lemma Placed.neg (h : Placed S m t c) : ∃ S', Placed S' (-m) (-t) c ∧ volume S' = volume S := by
  refine ⟨LinearIsometryEquiv.neg ℝ ⁻¹' S, ⟨convex_preimage _ h.convex, ball_preimage _ h.disc, ?_, ?_, fun e f he hf ↦ ?_⟩, volume_preimage _ _⟩
  · have := h.left; simp only [mem_preimage, LinearIsometryEquiv.coe_neg]; convert this using 1; ring
  · have := h.right; simp only [mem_preimage, LinearIsometryEquiv.coe_neg]; convert this using 1; ring
  · have := h.rect (-e) (-f) (sign_neg he) (sign_neg hf); rw [← neg_corner] at this
    simp only [mem_preimage, LinearIsometryEquiv.coe_neg]; convert this using 1; ring

lemma edist_eq_ofReal (z w : ℂ) {d : ℝ} (hd : 0 ≤ d) (h : (z.re - w.re) ^ 2 + (z.im - w.im) ^ 2 = d ^ 2) :
    edist z w = ENNReal.ofReal d := by
  rw [edist_dist, Complex.dist_eq_re_im, h, Real.sqrt_sq hd]

/-- **Five numbers.** -/
theorem exists_placed {S : Set ℂ} (hS : IsConvexCover S) : ∃ S' m t c, Placed S' m t c ∧ volume S' = volume S ∧
    0 ≤ m.re ∧ 0 ≤ m.im ∧ ‖c‖ = 1 ∧ 0 ≤ c.re := by
  obtain ⟨S₁, ⟨hc, h₁⟩, hv, hd⟩ := exists_centred hS
  obtain ⟨t₁, c₁, n₁, r₁, l₁⟩ : ∃ t₁ c₁ : ℂ, ‖c₁‖ = 1 ∧ t₁ + c₁ * (1 / 4) ∈ S₁ ∧ t₁ + c₁ * (-1 / 4) ∈ S₁ := by
    obtain ⟨γ, h, hγ⟩ := exists_twice (1 / 4) (-1 / 4)
    have hl : edist (1 / 4 : ℂ) (-1 / 4) + edist (-1 / 4 : ℂ) (1 / 4) = 1 := by
      rw [edist_eq_ofReal _ _ (d := 1 / 2) (by norm_num) (by norm_num), edist_eq_ofReal _ _ (d := 1 / 2) (by norm_num) (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
    obtain ⟨g, hg⟩ := h₁ γ ⟨h.1, by rw [h.2.1, h.2.2.1], by rw [h.2.2.2, hl]⟩
    have a := hg ⟨_, hγ (mem_insert _ _), rfl⟩
    have b := hg ⟨_, hγ (mem_insert_of_mem _ (mem_singleton _)), rfl⟩
    obtain ⟨t, c, n, e | e⟩ := isometry_form g
    · rw [e] at a b; exact ⟨t, c, n, a, b⟩
    · rw [e] at a b; exact ⟨t, c, n, by simpa [conj_four] using a, by simpa [conj_four] using b⟩
  obtain ⟨t₂, c₂, n₂, r₂⟩ : ∃ t₂ c₂ : ℂ, ‖c₂‖ = 1 ∧
      ∀ e f : ℝ, (e = 1 ∨ e = -1) → (f = 1 ∨ f = -1) → t₂ + c₂ * corner e f ∈ S₁ := by
    obtain ⟨γ, h, hγ⟩ := exists_quad (corner 1 1) (corner (-1) 1) (corner (-1) (-1)) (corner 1 (-1))
    have hl : edist (corner 1 1) (corner (-1) 1) + edist (corner (-1) 1) (corner (-1) (-1)) +
        (edist (corner (-1) (-1)) (corner 1 (-1)) + edist (corner 1 (-1)) (corner 1 1)) = 1 := by
      rw [edist_eq_ofReal _ _ (d := 181088 / 1048576) (by norm_num) (by norm_num [corner]),
        edist_eq_ofReal _ _ (d := 343200 / 1048576) (by norm_num) (by norm_num [corner]),
        edist_eq_ofReal _ _ (d := 181088 / 1048576) (by norm_num) (by norm_num [corner]),
        edist_eq_ofReal _ _ (d := 343200 / 1048576) (by norm_num) (by norm_num [corner]),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
    obtain ⟨g, hg⟩ := h₁ γ ⟨h.1, by rw [h.2.1, h.2.2.1], by rw [h.2.2.2, hl]⟩
    have k : ∀ e f : ℝ, (e = 1 ∨ e = -1) → (f = 1 ∨ f = -1) → g (corner e f) ∈ S₁ := by
      intro e f he hf
      refine hg ⟨_, hγ ?_, rfl⟩
      rcases he with rfl | rfl <;> rcases hf with rfl | rfl <;> simp
    obtain ⟨t, c, n, e | e⟩ := isometry_form g
    · exact ⟨t, c, n, fun x y hx hy ↦ by rw [← e]; exact k x y hx hy⟩
    · refine ⟨t, c, n, fun x y hx hy ↦ ?_⟩
      have := k x (-y) hx (sign_neg hy); rw [e, conj_corner, neg_neg] at this; exact this
  -- turn so that the segment is level
  have u₁ : c₁ * conj c₁ = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, n₁]; norm_num
  obtain ⟨S₂, m, t, c, h₂, v₂, nc⟩ : ∃ S₂ m t c, Placed S₂ m t c ∧ volume S₂ = volume S₁ ∧ ‖c‖ = 1 := by
    set L : ℂ ≃ₗᵢ[ℝ] ℂ := rotation ⟨c₁, by simpa [Submonoid.unitSphere] using n₁⟩ with hL
    have eL : ∀ z, L z = c₁ * z := fun z ↦ rfl
    refine ⟨L ⁻¹' S₁, conj c₁ * t₁, conj c₁ * t₂, conj c₁ * c₂,
      ⟨convex_preimage _ hc, ball_preimage _ hd, ?_, ?_, fun e f he hf ↦ ?_⟩, volume_preimage _ _, by simp [n₁, n₂]⟩
    · rw [mem_preimage, eL]; convert r₁ using 1; linear_combination t₁ * u₁
    · rw [mem_preimage, eL]; convert l₁ using 1; linear_combination t₁ * u₁
    · rw [mem_preimage, eL]; convert r₂ e f he hf using 1; linear_combination (t₂ + c₂ * corner e f) * u₁
  -- reflections
  obtain ⟨S₃, m, t, c, h₃, v₃, nc, hm⟩ : ∃ S₃ m t c, Placed S₃ m t c ∧ volume S₃ = volume S₁ ∧ ‖c‖ = 1 ∧ 0 ≤ m.re := by
    rcases le_total 0 m.re with hm | hm
    · exact ⟨S₂, m, t, c, h₂, v₂, nc, hm⟩
    · obtain ⟨S', h', v'⟩ := h₂.neg; exact ⟨S', -m, -t, c, h', v'.trans v₂, nc, by simpa using hm⟩
  obtain ⟨S₄, m, t, c, h₄, v₄, nc, hm, hm'⟩ : ∃ S₃ m t c, Placed S₃ m t c ∧ volume S₃ = volume S₁ ∧ ‖c‖ = 1 ∧ 0 ≤ m.re ∧ 0 ≤ m.im := by
    rcases le_total 0 m.im with hi | hi
    · exact ⟨S₃, m, t, c, h₃, v₃, nc, hm, hi⟩
    · obtain ⟨S', h', v'⟩ := h₃.conj
      exact ⟨S', _, _, _, h', v'.trans v₃, by simpa using nc, by simpa using hm, by simpa using hi⟩
  rcases le_total 0 c.re with hr | hr
  · exact ⟨S₄, m, t, c, h₄, v₄.trans hv, hm, hm', nc, hr⟩
  · exact ⟨S₄, m, t, -c, h₄.neg_c, v₄.trans hv, hm, hm', by simpa using nc, by simpa using hr⟩

end ConvexCover
