module

public import SmallCover.Sound
public import ConvexCover.Area

@[expose] public section

/-! The area of the pentagon (`docs/0008` §8). -/

open MeasureTheory Set
open ConvexCover (cr tri volume_tri)
namespace SmallCover

/-- The closed triangle with a corner at `A` and the sides `u` and `v` from it. -/
def piece (A u v : ℂ) : Set ℂ := {x | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b ≤ 1 ∧ x = A + a * u + b * v}

/-- A closed triangle lies in an open one that is larger by 1/100000. -/
lemma volume_piece (A : ℂ) {u v : ℂ} (h : 0 < cr u v) : volume (piece A u v) ≤ ENNReal.ofReal ((100001 / 100000) ^ 2 * cr u v / 2) := by
  let m : ℝ := 100001 / 100000
  have hm : 0 < cr (m * u) (m * v) := by
    have : cr (m * u) (m * v) = m ^ 2 * cr u v := by simp [cr]; ring
    rw [this]; positivity
  have sub : piece A u v ⊆ (fun x ↦ -(A - (1 / 300000 : ℝ) * (u + v)) + x) ⁻¹' tri (m * u) (m * v) := by
    rintro x ⟨a, b, ha, hb, hab, rfl⟩
    refine ⟨(a + 1 / 300000) / m, (b + 1 / 300000) / m, by positivity, by positivity, ?_, ?_⟩
    · rw [← add_div, div_lt_one (by positivity)]; simp only [m]; linarith
    · have hm0 : (m : ℂ) ≠ 0 := by simp only [m]; norm_num
      push_cast; field_simp; ring
  refine (measure_mono sub).trans ?_
  rw [measure_preimage_add, volume_tri hm]
  apply ENNReal.ofReal_le_ofReal; refine le_of_eq ?_
  simp only [cr, m, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring

/-- A point is in the triangle if it is on the inner side of its three lines. -/
lemma mem_piece {A u v x : ℂ} (h : 0 < cr u v) (h1 : 0 ≤ cr u (x - A)) (h2 : 0 ≤ cr (x - A) v) (h3 : cr u (x - A) + cr (x - A) v ≤ cr u v) :
    x ∈ piece A u v := by
  refine ⟨cr (x - A) v / cr u v, cr u (x - A) / cr u v, by positivity, by positivity, ?_, ?_⟩
  · rw [← add_div, div_le_one h]; linarith
  · have h' : (cr u v : ℂ) ≠ 0 := by exact_mod_cast h.ne'
    have e : (cr u v : ℂ) * (x - A) = cr (x - A) v * u + cr u (x - A) * v := by
      apply Complex.ext <;> simp [cr] <;> ring
    push_cast; field_simp; linear_combination e

/-! The corners `P_j`. -/
noncomputable def p0 : ℂ := ⟨2870624624725 / 51110219218944, 20565195082525 / 102220438437888⟩
noncomputable def p1 : ℂ := ⟨-11495719954325 / 80851265519616, 1079932259225 / 8983473946624⟩
noncomputable def p2 : ℂ := ⟨-94969406032775 / 431578910162944, -43036366662325 / 431578910162944⟩
noncomputable def p3 : ℂ := ⟨236210930675 / 12510951079936, -8090373300695 / 50043804319744⟩
noncomputable def p4 : ℂ := ⟨58175295222475 / 202547228704768, -24307949372175 / 405094457409536⟩

/-- The pentagon lies in three triangles. -/
lemma pent_subset : pent ⊆ piece p0 (p1 - p0) (p2 - p0) ∪ piece p0 (p2 - p0) (p3 - p0) ∪ piece p0 (p3 - p0) (p4 - p0) := by
  intro x hx
  have e0 := hx 0; have e1 := hx 1; have e2 := hx 2; have e3 := hx 3; have e4 := hx 4
  simp only [dot, nrm, nx, ny, cc, gg, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one] at e0 e1 e2 e3 e4
  push_cast at e0 e1 e2 e3 e4
  rcases le_total 0 (cr (x - p0) (p2 - p0)) with s2 | s2
  · left; left; apply mem_piece <;> simp only [cr, p0, p1, p2, Complex.sub_re, Complex.sub_im] at * <;> first | (norm_num; done) | linarith
  rcases le_total 0 (cr (x - p0) (p3 - p0)) with s3 | s3
  · left; right; apply mem_piece <;> simp only [cr, p0, p2, p3, Complex.sub_re, Complex.sub_im] at * <;> first | (norm_num; done) | linarith
  · right; apply mem_piece <;> simp only [cr, p0, p3, p4, Complex.sub_re, Complex.sub_im] at * <;> first | (norm_num; done) | linarith

theorem volume_pent : volume pent < ENNReal.ofReal 0.10996 := by
  have c1 : 0 < cr (p1 - p0) (p2 - p0) := by simp only [cr, p0, p1, p2, Complex.sub_re, Complex.sub_im]; norm_num
  have c2 : 0 < cr (p2 - p0) (p3 - p0) := by simp only [cr, p0, p2, p3, Complex.sub_re, Complex.sub_im]; norm_num
  have c3 : 0 < cr (p3 - p0) (p4 - p0) := by simp only [cr, p0, p3, p4, Complex.sub_re, Complex.sub_im]; norm_num
  calc volume pent ≤ _ := measure_mono pent_subset
    _ ≤ _ := (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
    _ ≤ _ := add_le_add (add_le_add (volume_piece p0 c1) (volume_piece p0 c2)) (volume_piece p0 c3)
    _ = ENNReal.ofReal ((100001 / 100000) ^ 2 * cr (p1 - p0) (p2 - p0) / 2 + (100001 / 100000) ^ 2 * cr (p2 - p0) (p3 - p0) / 2
        + (100001 / 100000) ^ 2 * cr (p3 - p0) (p4 - p0) / 2) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    _ < _ := by
      rw [ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
      simp only [cr, p0, p1, p2, p3, p4, Complex.sub_re, Complex.sub_im]; norm_num

lemma convex_pent : Convex ℝ pent := by
  intro x hx y hy a b ha hb hab j
  have h1 := mul_le_mul_of_nonneg_left (hx j) ha; have h2 := mul_le_mul_of_nonneg_left (hy j) hb
  have e : dot (nrm j) (a • x + b • y) = a * dot (nrm j) x + b * dot (nrm j) y := by simp [dot]; ring
  have : (cc j : ℝ) * gg = a * (cc j * gg) + b * (cc j * gg) := by rw [← add_mul, hab, one_mul]
  rw [e, this]; exact add_le_add h1 h2

/-- If the empty path is good, the pentagon is a cover. -/
theorem cover_of_good (h : Good []) : ConvexCover.IsConvexCover pent := ⟨convex_pent, fun γ hγ ↦ h γ hγ (by simp)⟩

end SmallCover
