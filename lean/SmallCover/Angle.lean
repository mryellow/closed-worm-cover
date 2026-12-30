module

public import SmallCover.Table
public import SmallCover.Length
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

@[expose] public section

/-! The order by angle (`docs/0008` §7.3), and Lemma 2 for a list of vectors in that order. -/

open Set Finset
namespace SmallCover

/-- The angle of a vector, in [0, 2π). -/
noncomputable def ang (z : ℂ) : ℝ := if 0 ≤ z.arg then z.arg else z.arg + 2 * Real.pi

lemma ang_nonneg (z : ℂ) : 0 ≤ ang z := by
  unfold ang; split
  · assumption
  · linarith [Complex.neg_pi_lt_arg z, Real.pi_pos]
lemma ang_lt (z : ℂ) : ang z < 2 * Real.pi := by
  unfold ang; split
  · linarith [Complex.arg_le_pi z, Real.pi_pos]
  · linarith
lemma polar_re (z : ℂ) : ‖z‖ * Real.cos (ang z) = z.re := by
  unfold ang; split
  · exact Complex.norm_mul_cos_arg z
  · rw [Real.cos_add_two_pi]; exact Complex.norm_mul_cos_arg z
lemma polar_im (z : ℂ) : ‖z‖ * Real.sin (ang z) = z.im := by
  unfold ang; split
  · exact Complex.norm_mul_sin_arg z
  · rw [Real.sin_add_two_pi]; exact Complex.norm_mul_sin_arg z
lemma polar (z : ℂ) : z = ‖z‖ • e (ang z) := by
  apply Complex.ext
  · simp [e, polar_re]
  · simp [e, polar_im]

/-- A vector of whole numbers as a point of the plane. -/
def cx (v : IV) : ℂ := ⟨v.1, v.2⟩

lemma ang_upper {v : IV} (h : ¬ Lo v) : ang (cx v) < Real.pi := by
  unfold Lo at h; push Not at h
  have h0 : 0 ≤ (cx v).arg := Complex.arg_nonneg_iff.2 (by simp only [cx]; exact_mod_cast h.1)
  rw [ang, ite_eq_left h0]
  refine lt_of_le_of_ne (Complex.arg_le_pi _) fun hc ↦ ?_
  obtain ⟨h1, h2⟩ := Complex.arg_eq_pi_iff.1 hc
  simp only [cx] at h1 h2
  have h1 : v.1 < 0 := by exact_mod_cast h1
  have h2 : v.2 = 0 := by exact_mod_cast h2
  have := h.2 h2; omega

lemma ang_lower {v : IV} (h : Lo v) : Real.pi ≤ ang (cx v) := by
  rcases h with h | ⟨h1, h2⟩
  · have h0 : (cx v).arg < 0 := Complex.arg_neg_iff.2 (by simp only [cx]; exact_mod_cast h)
    rw [ang, ite_eq_right (not_le.2 h0)]; linarith [Complex.neg_pi_lt_arg (cx v)]
  · have : (cx v).arg = Real.pi := Complex.arg_eq_pi_iff.2 ⟨by simp only [cx]; exact_mod_cast h2, by simp only [cx]; exact_mod_cast h1⟩
    rw [ang, this, ite_eq_left Real.pi_pos.le]

lemma cx_ne {v : IV} (h : v ≠ (0, 0)) : 0 < ‖cx v‖ := by
  rw [norm_pos_iff]; intro hc; apply h
  have h1 := congrArg Complex.re hc; have h2 := congrArg Complex.im hc
  simp only [cx, Complex.zero_re, Complex.zero_im] at h1 h2
  exact Prod.ext (by exact_mod_cast h1) (by exact_mod_cast h2)

lemma before_ang {u v : IV} (hu : u ≠ (0, 0)) (hv : v ≠ (0, 0)) (h : Before u v) : ang (cx u) ≤ ang (cx v) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact (ang_upper h1).le.trans (ang_lower h2)
  by_contra hc
  push Not at hc
  have d : ang (cx u) - ang (cx v) < Real.pi := by
    by_cases l : Lo u
    · linarith [ang_lower (h1.1 l), ang_lt (cx u)]
    · linarith [ang_upper l, ang_nonneg (cx v)]
  have s := Real.sin_pos_of_pos_of_lt_pi (sub_pos.2 hc) d
  have h2 : (0 : ℝ) ≤ u.1 * v.2 - u.2 * v.1 := by exact_mod_cast h2
  have a1 : (u.1 : ℝ) = ‖cx u‖ * Real.cos (ang (cx u)) := (polar_re (cx u)).symm
  have a2 : (u.2 : ℝ) = ‖cx u‖ * Real.sin (ang (cx u)) := (polar_im (cx u)).symm
  have b1 : (v.1 : ℝ) = ‖cx v‖ * Real.cos (ang (cx v)) := (polar_re (cx v)).symm
  have b2 : (v.2 : ℝ) = ‖cx v‖ * Real.sin (ang (cx v)) := (polar_im (cx v)).symm
  rw [a1, a2, b1, b2] at h2
  have := mul_pos (mul_pos (cx_ne hu) (cx_ne hv)) s
  rw [Real.sin_sub] at this
  nlinarith

lemma sum_getD (f : ℂ → ℝ) : ∀ (l : List ℂ), ∑ i ∈ range l.length, f (l.getD i 0) = (l.map f).sum
  | [] => by simp
  | a :: l => by rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons, ← sum_getD f l]; simp [add_comm]
lemma sum_take : ∀ (l : List ℂ) (k : ℕ), k ≤ l.length → ∑ i ∈ range k, l.getD i 0 = (l.take k).sum
  | [], k, h => by have : k = 0 := by simpa using h
                   subst this; simp
  | a :: l, 0, _ => by simp
  | a :: l, k + 1, h => by
    rw [Finset.sum_range_succ', List.take_succ_cons, List.sum_cons, ← sum_take l k (by simpa using h)]; simp [add_comm]

/-- Lemma 2, for a list. -/
theorem forced_list {γ : ℝ → ℂ} (hc : ContinuousOn γ (Icc 0 1)) (h01 : γ 0 = γ 1) (hv : eVariationOn γ (Icc 0 1) ≤ ENNReal.ofReal 1)
    (l : List ℂ) (hl : l ≠ []) (ch : l.IsChain fun u v ↦ ang u ≤ ang v) (h0 : l.sum = 0) (z : ℂ) (R : ℝ)
    (hR : ∀ k < l.length, ‖(l.take (k + 1)).sum - z‖ ≤ R) : (l.map (supp (γ '' Icc 0 1))).sum ≤ R := by
  have npos : 0 < l.length := List.length_pos_iff.2 hl
  have hpw : l.Pairwise fun u v ↦ ang u ≤ ang v := by
    haveI : IsTrans ℂ fun u v ↦ ang u ≤ ang v := ⟨fun _ _ _ ↦ le_trans⟩
    exact List.isChain_iff_pairwise.1 ch
  let θ : ℕ → ℝ := fun k ↦ if k < l.length then ang (l.getD k 0) else ang (l.getD 0 0) + 2 * Real.pi
  have θn : θ l.length = θ 0 + 2 * Real.pi := by simp only [θ, lt_irrefl, npos, ite_true, ite_false]
  have mono : MonotoneOn θ (Set.Iic l.length) := by
    intro i hi j hj hij
    simp only [Set.mem_Iic] at hi hj
    rcases eq_or_lt_of_le hij with rfl | hij
    · exact le_rfl
    have hi' : i < l.length := by omega
    by_cases hj' : j < l.length
    · simp only [θ, hi', hj', ite_true]
      have := List.pairwise_iff_getElem.1 hpw i j hi' hj' hij
      simpa [List.getD, hi', hj'] using this
    · simp only [θ, hi', hj', ite_true, ite_false]
      linarith [ang_lt (l.getD i 0), ang_nonneg (l.getD 0 0)]
  have := forced_length hc h01 zero_le_one hv l.length (fun k ↦ l.getD k 0) θ (fun k ↦ ‖l.getD k 0‖) mono θn (fun _ _ ↦ norm_nonneg _)
    (fun k hk ↦ by simp only [θ, hk, ite_true]; exact polar _) (by rw [sum_take l _ le_rfl, List.take_length, h0]) z R
    (fun k hk ↦ by rw [sum_take l _ hk]; exact hR k hk)
  rwa [sum_getD, mul_one] at this

lemma within_take {R : ℕ} : ∀ (l : List IV) (s : IV), Within R s l → ∀ k < l.length, ‖((l.map cx).take (k + 1)).sum - (- cx s)‖ ≤ R
  | [], _, _, k, hk => by simp at hk
  | v :: l, s, ⟨h1, h2⟩, k, hk => by
    have e1 : cx (s.1 + v.1, s.2 + v.2) = cx s + cx v := by apply Complex.ext <;> simp [cx]
    cases k with
    | zero =>
      have h : (((s.1 + v.1 : ℤ) : ℝ)) ^ 2 + ((s.2 + v.2 : ℤ) : ℝ) ^ 2 ≤ (R : ℝ) ^ 2 := by exact_mod_cast h1
      have e2 : (((v :: l).map cx).take (0 + 1)).sum - (- cx s) = cx (s.1 + v.1, s.2 + v.2) := by rw [e1]; simp [add_comm]
      rw [e2]
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp only [cx]; nlinarith
    | succ k =>
      have := within_take l _ h2 k (by simpa using hk)
      rw [e1] at this
      rw [List.map_cons, List.take_succ_cons, List.sum_cons]
      convert this using 2; ring

end SmallCover
