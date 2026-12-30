module

public import SmallCover.Angle
public import SmallCover.Shift
public import ConvexCover.Defs
public import Mathlib.Analysis.Complex.Isometry

@[expose] public section

/-! The pentagon, what a branch and a leaf prove, and that the check of a part proves that its path is good (`docs/0008` §3, §4, §6, §7). -/

open Set
open ConvexCover (IsClosedUnitCurve)
open scoped Pointwise
namespace SmallCover

/-- The offsets of the pentagon, in units of 2^-20. -/
def cc : Fin 5 → ℤ := ![741926099, 698151764, 736732240, 642013833, 667813802]
/-- The unit of the offsets: 10000 / (9850 · 2^20). -/
noncomputable def gg : ℝ := 10000 / 10328473600
lemma gg_pos : 0 < gg := by unfold gg; norm_num

/-- The pentagon. -/
def pent : Set ℂ := {x | ∀ j, dot (nrm j) x ≤ cc j * gg}

/-- `K` exceeds the relation of the step at its turn. -/
def Exceeds (K : Set ℂ) (s : Step) : Prop := (s.d * relC s.r : ℕ) * gg < (s.vs.map fun v ↦ supp K (cx v)).sum

/-- A path is good if each closed curve of length 1 that exceeds the relations of all its steps has a congruent copy in the pentagon. -/
def Good (l : List Step) : Prop :=
  ∀ γ, IsClosedUnitCurve γ → (∀ s ∈ l, Exceeds (γ '' Icc 0 1) s) → ∃ g : ℂ ≃ᵢ ℂ, g '' (γ '' Icc 0 1) ⊆ pent

lemma supp_smul (K : Set ℂ) {a : ℝ} (ha : 0 ≤ a) (v : ℂ) : supp K (a • v) = a * supp K v := by
  have : dot (a • v) '' K = a • (dot v '' K) := by
    rw [← Set.image_smul, Set.image_image]; exact Set.image_congr fun x _ ↦ smul_dot a v x
  rw [supp, this, Real.sSup_smul_of_nonneg ha, smul_eq_mul, supp]

lemma supp_scale (K : Set ℂ) (a : ℕ) (v : IV) : supp K (cx (scale a v)) = a * supp K (cx v) := by
  rw [← supp_smul K (Nat.cast_nonneg a)]; congr 1; apply Complex.ext <;> simp [cx, scale]

/-! ### The turn of a step -/

lemma turn_sq (s : Step) : s.cq ^ 2 + s.sq ^ 2 = (s.d : ℤ) ^ 2 := by
  have ec : s.c = 16777216 - s.a * s.a := sq_sub s.a 16777216
  have es : s.s = 8192 * s.a := rfl
  have ed : (s.d : ℤ) = 16777216 + s.a * s.a := by
    simp only [Step.d, Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul, Int.natCast_natAbs, abs_mul_abs_self, Nat.cast_ofNat]
  have : s.c ^ 2 + s.s ^ 2 = (s.d : ℤ) ^ 2 := by rw [ec, es, ed]; ring
  rw [← this]; unfold Step.cq Step.sq; split <;> ring
lemma d_pos (s : Step) : 0 < s.d := by simp only [Step.d, Nat.add_eq]; omega

lemma mn_sum (r : ℕ) : ((mn r).map Prod.fst).sum = 0 ∧ ((mn r).map Prod.snd).sum = 0 := by
  match r with
  | 0 | 1 | 2 | _ + 3 => simp only [mn]; decide
lemma mn_ne (r : ℕ) : ∀ v ∈ mn r, v ≠ (0, 0) := by
  match r with
  | 0 | 1 | 2 | _ + 3 => simp only [mn]; decide

lemma tv_ne (s : Step) {v : IV} (hv : v ≠ (0, 0)) : s.tv v ≠ (0, 0) := by
  intro h
  have h1 : s.cq * v.1 + s.sq * v.2 = 0 := congrArg Prod.fst h
  have h2 : s.cq * v.2 - s.sq * v.1 = 0 := by
    have := congrArg Prod.snd h; simp only [Step.tv] at this
    split at this
    · exact neg_eq_zero.1 this
    · exact this
  have h3 : (s.d : ℤ) ^ 2 * (v.1 ^ 2 + v.2 ^ 2) = 0 := by
    rw [← turn_sq]; linear_combination (s.cq * v.1 + s.sq * v.2) * h1 + (s.cq * v.2 - s.sq * v.1) * h2
  have hd : (s.d : ℤ) ^ 2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast (d_pos s).ne')
  have h4 := (mul_eq_zero.1 h3).resolve_left hd
  exact hv (Prod.ext (by nlinarith [sq_nonneg v.1, sq_nonneg v.2]) (by nlinarith [sq_nonneg v.1, sq_nonneg v.2]))

lemma vs_sum (s : Step) (a : ℕ) : ((s.vs.map (scale a)).map cx).sum = 0 := by
  obtain ⟨u, v, w, e⟩ := mn_len s.r
  have h := mn_sum s.r
  rw [e] at h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h
  have h1 : (u.1 : ℝ) + (v.1 + w.1) = 0 := by exact_mod_cast h.1
  have h2 : (u.2 : ℝ) + (v.2 + w.2) = 0 := by exact_mod_cast h.2
  rw [Step.vs, e]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  apply Complex.ext
  · simp only [cx, scale, Step.tv, Complex.add_re, Complex.zero_re]; push_cast
    linear_combination (a * s.cq : ℝ) * h1 + (a * s.sq : ℝ) * h2
  · simp only [cx, scale, Step.tv, Complex.add_im, Complex.zero_im]
    split <;> push_cast
    · linear_combination (-(a * s.cq) : ℝ) * h2 + (a * s.sq : ℝ) * h1
    · linear_combination (a * s.cq : ℝ) * h2 - (a * s.sq : ℝ) * h1

/-! ### A leaf -/

lemma allv_cons (x : ℕ × Step) (l : List (ℕ × Step)) : allv (x :: l) = x.2.vs.map (scale x.1) ++ allv l := rfl

lemma allv_sum (l : List (ℕ × Step)) : ((allv l).map cx).sum = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [allv_cons, List.map_append, List.sum_append, ih, vs_sum, add_zero]

lemma force_lt (K : Set ℂ) (l : List (ℕ × Step)) (h : ∀ x ∈ l, 1 ≤ x.1 ∧ Exceeds K x.2) :
    (force l : ℝ) * gg ≤ ((allv l).map fun v ↦ supp K (cx v)).sum ∧ (l ≠ [] → (force l : ℝ) * gg < ((allv l).map fun v ↦ supp K (cx v)).sum) := by
  induction l with
  | nil => simp [force, allv]
  | cons x l ih =>
    have ih := (ih fun y hy ↦ h y (List.mem_cons_of_mem _ hy)).1
    obtain ⟨h1, h2⟩ := h x List.mem_cons_self
    have key : (force (x :: l) : ℝ) * gg < ((allv (x :: l)).map fun v ↦ supp K (cx v)).sum := by
      have e : ((x.2.vs.map (scale x.1)).map fun v ↦ supp K (cx v)).sum = x.1 * (x.2.vs.map fun v ↦ supp K (cx v)).sum := by
        rw [List.map_map, ← List.sum_map_mul_left]; congr 1; exact List.map_congr_left fun v _ ↦ supp_scale K x.1 v
      have hx : (0 : ℝ) < x.1 := by exact_mod_cast h1
      have := mul_lt_mul_of_pos_left h2 hx
      rw [allv_cons, List.map_append, List.sum_append, e]
      have e2 : force (x :: l) = x.1 * (x.2.d * relC x.2.r) + force l := rfl
      rw [e2]; push_cast at this ⊢; nlinarith
    exact ⟨key.le, fun _ ↦ key⟩

lemma good_leaf {l : List Step} (hl : ∀ s ∈ l, s.a' ≤ 8192) {w o p q : ℕ} (h : leafOk (kept l w) o p q = true) : Good l := by
  intro γ hγ hK
  exfalso
  obtain ⟨R, L, z, hR, hF, perm, ch, wi⟩ := leafOk_spec (fun x hx ↦ ⟨hl _ (kept_mem hx).1, (kept_mem hx).2.2⟩) h
  have ne : kept l w ≠ [] := by
    intro h0; rw [h0] at hF; simp only [force] at hF; omega
  have low := (force_lt (γ '' Icc 0 1) (kept l w) fun x hx ↦ ⟨(kept_mem hx).2.1, hK _ (kept_mem hx).1⟩).2 ne
  have nz : ∀ v ∈ L, v ≠ (0, 0) := by
    intro v hv
    obtain ⟨x, hx, hv⟩ := List.mem_flatMap.1 (perm.mem_iff.1 hv)
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
    obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hu
    have h1 := tv_ne x.2 (mn_ne _ n hn)
    have h2 : (x.1 : ℤ) ≠ 0 := by have := (kept_mem hx).2.1; omega
    intro hc
    have c1 : (x.1 : ℤ) * (x.2.tv n).1 = 0 := congrArg Prod.fst hc
    have c2 : (x.1 : ℤ) * (x.2.tv n).2 = 0 := congrArg Prod.snd hc
    exact h1 (Prod.ext ((mul_eq_zero.1 c1).resolve_left h2) ((mul_eq_zero.1 c2).resolve_left h2))
  have Lne : L ≠ [] := by
    rintro rfl
    have := perm.length_eq
    rw [allv_len] at this
    cases hk : kept l w with
    | nil => exact ne hk
    | cons x k => rw [hk] at this; simp only [len3, Nat.add_eq, List.length_nil] at this; omega
  have high := forced_list hγ.1 hγ.2.1 (by rw [hγ.2.2, ENNReal.ofReal_one]) (L.map cx) (by simpa using Lne)
    (by rw [List.isChain_map]; exact List.IsChain.imp_of_mem_imp (fun u v hu hv h ↦ before_ang (nz u hu) (nz v hv) h) ch)
    (by rw [(perm.map cx).sum_eq, allv_sum]) (-cx z) R (fun k hk ↦ within_take L z wi k (by simpa using hk))
  rw [List.map_map, (perm.map _).sum_eq] at high
  have e : (R : ℝ) ≤ force (kept l w) * gg := by
    have : (R : ℝ) * 10328473600 ≤ force (kept l w) * 10000 := by exact_mod_cast hF
    unfold gg; rw [mul_div_assoc', le_div_iff₀ (by norm_num)]; exact this
  have : ((allv (kept l w)).map (supp (γ '' Icc 0 1) ∘ cx)).sum = ((allv (kept l w)).map fun v ↦ supp (γ '' Icc 0 1) (cx v)).sum := rfl
  linarith

/-! ### A branch -/

/-- The turn of a step, as an isometry of the plane. -/
lemma exists_turn (s : Step) : ∃ ρ : ℂ ≃ᵢ ℂ, ∀ (n : IV) (x : ℂ), dot (cx n) (ρ x) = dot (cx (s.tv n)) x / s.d := by
  have hd : (0 : ℝ) < s.d := by exact_mod_cast d_pos s
  have sq : (s.cq : ℝ) ^ 2 + (s.sq : ℝ) ^ 2 = (s.d : ℝ) ^ 2 := by exact_mod_cast turn_sq s
  let u : ℂ := ⟨s.cq / s.d, s.sq / s.d⟩
  have hu : ‖u‖ = 1 := by
    have : Complex.normSq u = 1 := by rw [Complex.normSq_apply]; simp only [u]; field_simp; linarith
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← Complex.normSq_eq_norm_sq, this, one_pow]
  let c : Circle := ⟨u, mem_sphere_zero_iff_norm.2 hu⟩
  have hc : ∀ x, rotation c x = u * x := fun x ↦ rotation_apply c x
  cases hf : s.f with
  | false =>
    refine ⟨(rotation c).toIsometryEquiv, fun n x ↦ ?_⟩
    change dot (cx n) (rotation c x) = _
    rw [hc]; simp only [dot, cx, Step.tv, hf, u, Complex.mul_re, Complex.mul_im, Bool.false_eq_true, ite_false]; push_cast; field_simp; ring
  | true =>
    refine ⟨(Complex.conjLIE.trans (rotation c)).toIsometryEquiv, fun n x ↦ ?_⟩
    change dot (cx n) (rotation c (Complex.conjLIE x)) = _
    rw [hc]; simp only [dot, cx, Step.tv, hf, u, Complex.mul_re, Complex.mul_im, Complex.conjLIE_apply, Complex.conj_re, Complex.conj_im, ite_true]
    push_cast; field_simp; ring

/-- The normals as whole numbers. -/
def nn (j : Fin 5) : IV := (nx j, ny j)
lemma cx_nn (j : Fin 5) : cx (nn j) = nrm j := rfl

lemma tv_smul (s : Step) (m : ℕ) (v : IV) : s.tv ((m : ℤ) * v.1, (m : ℤ) * v.2) = scale m (s.tv v) := by
  simp only [Step.tv, scale]; refine Prod.ext (by ring) ?_
  simp only; split <;> ring

/-- If the relation `(i, j, k)` does not allow a shift, the curve exceeds it. -/
lemma exceeds_of (K : Set ℂ) (s : Step) (i j k : Fin 5) (mi mj mk : ℕ)
    (hm : mn s.r = [((mi : ℤ) * (nn i).1, (mi : ℤ) * (nn i).2), ((mj : ℤ) * (nn j).1, (mj : ℤ) * (nn j).2), ((mk : ℤ) * (nn k).1, (mk : ℤ) * (nn k).2)])
    (hC : (relC s.r : ℤ) = mi * cc i + mj * cc j + mk * cc k)
    (h : (mi : ℝ) * (cc i * gg - supp K (cx (s.tv (nn i))) / s.d) + mj * (cc j * gg - supp K (cx (s.tv (nn j))) / s.d)
      + mk * (cc k * gg - supp K (cx (s.tv (nn k))) / s.d) < 0) : Exceeds K s := by
  have hd : (0 : ℝ) < s.d := by exact_mod_cast d_pos s
  have hC : (relC s.r : ℝ) = mi * cc i + mj * cc j + mk * cc k := by exact_mod_cast hC
  rw [Exceeds, Step.vs, hm]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, tv_smul, supp_scale]
  have := mul_neg_of_pos_of_neg hd h
  have e : (s.d : ℝ) * ((mi : ℝ) * (cc i * gg - supp K (cx (s.tv (nn i))) / s.d) + mj * (cc j * gg - supp K (cx (s.tv (nn j))) / s.d)
      + mk * (cc k * gg - supp K (cx (s.tv (nn k))) / s.d)) = s.d * relC s.r * gg
        - (mi * supp K (cx (s.tv (nn i))) + (mj * supp K (cx (s.tv (nn j))) + mk * supp K (cx (s.tv (nn k))))) := by
    rw [hC]; field_simp; ring
  rw [e] at this; push_cast; linarith

lemma good_turn (f : Bool) (q a' : ℕ) (_ : a' ≤ 8192) {l : List Step} (g0 : Good (⟨f, q, a', 0⟩ :: l)) (g1 : Good (⟨f, q, a', 1⟩ :: l))
    (g2 : Good (⟨f, q, a', 2⟩ :: l)) (g3 : Good (⟨f, q, a', 3⟩ :: l)) : Good l := by
  intro γ hγ hK
  set K := γ '' Icc 0 1 with hKd
  have hcK : IsCompact K := isCompact_Icc.image_of_continuousOn hγ.1
  have ex : ∀ r, Good (⟨f, q, a', r⟩ :: l) → Exceeds K ⟨f, q, a', r⟩ → ∃ g : ℂ ≃ᵢ ℂ, g '' K ⊆ pent := by
    intro r hg he
    refine hg γ hγ fun s hs ↦ ?_
    rcases List.mem_cons.1 hs with rfl | hs
    · exact he
    · exact hK s hs
  let s : Step := ⟨f, q, a', 0⟩
  have hd : (0 : ℝ) < s.d := by exact_mod_cast d_pos s
  let b : Fin 5 → ℝ := fun j ↦ cc j * gg - supp K (cx (s.tv (nn j))) / s.d
  by_cases h0 : Holds b 0
  swap
  · exact ex 0 g0 (exceeds_of K _ 0 1 3 10035996 9374628 15835128 (by change mn 0 = _; decide) (by change (relC 0 : ℤ) = _; decide) (by
      have h' : ((10035996 : ℕ) : ℝ) * b 0 + ((9374628 : ℕ) : ℝ) * b 1 + ((15835128 : ℕ) : ℝ) * b 3 < 0 := by
        have := not_le.1 h0; simpa [rel, crs, nx, ny] using this
      exact h'))
  by_cases h1 : Holds b 1
  swap
  · exact ex 1 g1 (exceeds_of K _ 0 1 4 426648 15688454 15835128 (by change mn 1 = _; decide) (by change (relC 1 : ℤ) = _; decide) (by
      have h' : ((426648 : ℕ) : ℝ) * b 0 + ((15688454 : ℕ) : ℝ) * b 1 + ((15835128 : ℕ) : ℝ) * b 4 < 0 := by
        have := not_le.1 h1; simpa [rel, crs, nx, ny] using this
      exact h'))
  by_cases h2 : Holds b 2
  swap
  · exact ex 2 g2 (exceeds_of K _ 0 2 3 16714141 9374628 14672710 (by change mn 2 = _; decide) (by change (relC 2 : ℤ) = _; decide) (by
      have h' : ((16714141 : ℕ) : ℝ) * b 0 + ((9374628 : ℕ) : ℝ) * b 2 + ((14672710 : ℕ) : ℝ) * b 3 < 0 := by
        have := not_le.1 h2; simpa [rel, crs, nx, ny] using this
      exact h'))
  by_cases h3 : Holds b 3
  swap
  · exact ex 3 g3 (exceeds_of K _ 0 2 4 12804113 15688454 14672710 (by change mn 3 = _; decide) (by change (relC 3 : ℤ) = _; decide) (by
      have h' : ((12804113 : ℕ) : ℝ) * b 0 + ((15688454 : ℕ) : ℝ) * b 2 + ((14672710 : ℕ) : ℝ) * b 4 < 0 := by
        have := not_le.1 h3; simpa [rel, crs, nx, ny] using this
      exact h'))
  obtain ⟨t, ht⟩ := shift_exists b (fun r ↦ by fin_cases r <;> assumption)
  obtain ⟨ρ, hρ⟩ := exists_turn s
  refine ⟨ρ.trans (IsometryEquiv.addRight t), ?_⟩
  rintro _ ⟨x, hx, rfl⟩ j
  have e : (ρ.trans (IsometryEquiv.addRight t)) x = ρ x + t := rfl
  have hb : dot (cx (s.tv (nn j))) x ≤ supp K (cx (s.tv (nn j))) :=
    le_csSup (hcK.image (continuous_dot _)).bddAbove ⟨x, hx, rfl⟩
  have hs : dot (nrm j) (ρ x + t) = dot (nrm j) (ρ x) + dot (nrm j) t := by simp [dot]; ring
  rw [e, hs, ← cx_nn, hρ, cx_nn]
  have h4 := ht j
  have h5 := div_le_div_of_nonneg_right hb hd.le
  simp only [b] at h4; linarith

/-! ### A part -/

lemma inRange_mem {l : List Step} (h : inRange l = true) : ∀ s ∈ l, s.a' ≤ 8192 := by
  induction l with
  | nil => simp
  | cons s l ih =>
    obtain ⟨h1, h2⟩ := and_of h
    intro t ht
    rcases List.mem_cons.1 ht with rfl | ht
    · exact Nat.le_of_ble_eq_true h1
    · exact ih h2 t ht

lemma good_of_tree : ∀ (t : Tree) (l : List Step), (∀ s ∈ l, s.a' ≤ 8192) → check t l = true → Good l
  | .leaf _ _ _ _, _, hl, h => good_leaf hl h
  | .turn f q a' t0 t1 t2 t3, l, hl, h => by
    obtain ⟨ha, h⟩ := and_of h
    obtain ⟨h0, h⟩ := and_of h
    obtain ⟨h1, h⟩ := and_of h
    obtain ⟨h2, h3⟩ := and_of h
    have ha := Nat.le_of_ble_eq_true ha
    have hl' : ∀ r, ∀ s ∈ (⟨f, q, a', r⟩ : Step) :: l, s.a' ≤ 8192 := fun r s hs ↦ by
      rcases List.mem_cons.1 hs with rfl | hs
      · exact ha
      · exact hl s hs
    exact good_turn f q a' ha (good_of_tree t0 _ (hl' 0) h0) (good_of_tree t1 _ (hl' 1) h1) (good_of_tree t2 _ (hl' 2) h2) (good_of_tree t3 _ (hl' 3) h3)

/-- The check of a part proves that its path is good. -/
theorem good_of_check {l : List Step} (t : Tree) (h : Bool.and (inRange l) (check t l) = true) : Good l :=
  good_of_tree t l (inRange_mem (and_of h).1) (and_of h).2

end SmallCover
