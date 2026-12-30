module

public import TwoCuts.Facts
public import TwoCuts.Shift
public import TwoCuts.Area
public import ConvexCover.Defs
public import Mathlib.Analysis.Complex.Isometry

@[expose] public section

/-! From a closed curve of length 1 to the function h of the tree, and from the tree to the cover (`docs/0010` §4 to §7). -/

open Set Finset SmallCover
namespace TwoCuts

/-! ### The angles are counted from the place with the least width -/

lemma sum_shift (g : ℕ → ℝ) (per : ∀ k, g (k + 144) = g k) (n : ℕ) : ∑ j ∈ range 144, g (n + j) = ∑ j ∈ range 144, g j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← ih]
    have a := Finset.sum_range_succ (fun j ↦ g (n + j)) 144
    have b := Finset.sum_range_succ' (fun j ↦ g (n + j)) 144
    rw [a, per, add_zero] at b
    have c : ∑ j ∈ range 144, g (n + 1 + j) = ∑ j ∈ range 144, g (n + (j + 1)) := Finset.sum_congr rfl fun j _ ↦ by congr 1; ring
    rw [c]; linarith

theorem facts_of_curve {γ : ℝ → ℂ} (hc : ContinuousOn γ (Icc 0 1)) (h01 : γ 0 = γ 1) (hv : eVariationOn γ (Icc 0 1) ≤ 1) (h0 : γ 0 = 0) :
    ∃ θ : ℝ, Facts fun y ↦ supp (γ '' Icc 0 1) (e (θ + Real.pi / 1152 * y)) := by
  have hpi := Real.pi_pos
  have hK : IsCompact (γ '' Icc 0 1) := isCompact_Icc.image_of_continuousOn hc
  have ne : (γ '' Icc 0 1).Nonempty := ⟨γ 0, 0, by simp, rfl⟩
  obtain ⟨x, hx⟩ := exists_turn_num hc h01 hv
  set K := γ '' Icc 0 1 with hKd
  let g : ℕ → ℝ := fun k ↦ supp K (e (x + Real.pi / 72 * k))
  have gper : ∀ k, g (k + 144) = g k := fun k ↦ by
    simp only [g]; rw [← e_period (x + Real.pi / 72 * k)]; congr 2; push_cast; ring
  let D : ℕ → ℝ := fun k ↦ g k + g (k + 72)
  have Dper : ∀ k, D (k + 72) = D k := fun k ↦ by
    simp only [D]; rw [show k + 72 + 72 = k + 144 by ring, gper]; ring
  have Dmod : ∀ n k, D (k + 72 * n) = D k := by
    intro n; induction n with
    | zero => simp
    | succ n ih => intro k; rw [show k + 72 * (n + 1) = k + 72 * n + 72 by ring, Dper, ih]
  obtain ⟨m, _, hm⟩ := (range 72).exists_min_image D ⟨0, by simp⟩
  have least : ∀ k, D m ≤ D k := fun k ↦ by
    rw [← Nat.mod_add_div k 72, Dmod]; exact hm _ (Finset.mem_range.2 (Nat.mod_lt _ (by norm_num)))
  have all : ∑ j ∈ range 72, D j = ∑ j ∈ range 144, g j := by
    rw [show 144 = 72 + 72 by norm_num, Finset.sum_range_add, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [D]; rw [add_comm j 72]
  have sum72 : 72 * D m ≤ bigM / 2 ^ 40 := by
    refine le_trans ?_ hx
    rw [← all]
    have := Finset.card_nsmul_le_sum (range 72) D (D m) fun j _ ↦ least j
    simpa using this
  have at16 : ∀ j : ℕ, supp K (e (x + Real.pi / 72 * m + Real.pi / 1152 * (16 * j : ℕ))) = g (m + j) := fun j ↦ by
    simp only [g]; congr 2; push_cast; ring
  have at16' : ∀ j : ℕ, supp K (e (x + Real.pi / 72 * m + Real.pi / 1152 * (16 * j + 1152 : ℕ))) = g (m + j + 72) := fun j ↦ by
    simp only [g]; congr 2; push_cast; ring
  have z0 := at16 0; have z1 := at16' 0
  simp only [mul_zero, zero_add, add_zero] at z0 z1
  refine ⟨x + Real.pi / 72 * m, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro y; rw [← e_period (x + Real.pi / 72 * m + Real.pi / 1152 * y)]; congr 2; push_cast; ring
  · intro y; exact (supp_half hc h01 hv h0 _).1
  · intro y; exact (supp_half hc h01 hv h0 _).2
  · intro y a b hab
    rcases Nat.eq_zero_or_pos (a + b) with z | z
    · obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
      simp [sn]
    · have abR : (a : ℝ) + b ≤ 32 := by exact_mod_cast hab
      have abP : (0 : ℝ) < a + b := by exact_mod_cast z
      have k := supp_conv hK ne (u := x + Real.pi / 72 * m + Real.pi / 1152 * y) (v := x + Real.pi / 72 * m + Real.pi / 1152 * (y + a : ℕ)) (w := x + Real.pi / 72 * m + Real.pi / 1152 * (y + a + b : ℕ))
        (by push_cast; have : 0 ≤ Real.pi / 1152 * a := by positivity
            linarith) (by push_cast; have : 0 ≤ Real.pi / 1152 * b := by positivity
                          linarith)
        (by push_cast; have : 0 < Real.pi / 1152 * (a + b) := by positivity
            linarith) (by push_cast; have : Real.pi / 1152 * (a + b) ≤ Real.pi / 1152 * 32 := by gcongr
                          linarith)
      have e1 : x + Real.pi / 72 * m + Real.pi / 1152 * (y + a + b : ℕ) - (x + Real.pi / 72 * m + Real.pi / 1152 * y) = Real.pi / 1152 * (a + b : ℕ) := by push_cast; ring
      have e2 : x + Real.pi / 72 * m + Real.pi / 1152 * (y + a + b : ℕ) - (x + Real.pi / 72 * m + Real.pi / 1152 * (y + a : ℕ)) = Real.pi / 1152 * b := by push_cast; ring
      have e3 : x + Real.pi / 72 * m + Real.pi / 1152 * (y + a : ℕ) - (x + Real.pi / 72 * m + Real.pi / 1152 * y) = Real.pi / 1152 * a := by push_cast; ring
      rw [e1, e2, e3] at k; exact k
  · rw [Finset.sum_congr rfl fun j _ ↦ at16 j, sum_shift g gper]; exact hx
  · intro j; rw [at16, at16', z0, z1]; exact least (m + j)
  · rw [z0, z1]
    have b : (bigM : ℝ) / 2 ^ 40 ≤ 72 * w₁ := by unfold bigM w₁ W1; norm_num
    have : 72 * D m ≤ 72 * w₁ := sum72.trans b
    exact le_of_mul_le_mul_left this (by norm_num)

/-! ### A curve with no copy is stopped at each angle -/

/-- The angle `φ` further on, or back. -/
def on (f : Bool) (X φ : ℝ) : ℝ := match f with | false => X + φ | true => X - φ

/-- The turn, or the turn after a reflection, that takes the angle `X` to 0. -/
lemma exists_iso (X : ℝ) (f : Bool) (v : ℂ) : ∃ G : ℂ ≃ᵢ ℂ, ∀ φ z, dot (e φ) (G z) = dot (e (on f X φ)) (z + v) := by
  have hc : ∀ (Y : ℝ) z, rotation (Circle.exp Y) z = e Y * z := fun Y z ↦ by
    rw [rotation_apply, Circle.coe_exp, e_eq, mul_comm Complex.I]
  cases f with
  | false =>
    refine ⟨(IsometryEquiv.addRight v).trans (rotation (Circle.exp (-X))).toIsometryEquiv, fun φ z ↦ ?_⟩
    change dot (e φ) (rotation (Circle.exp (-X)) (z + v)) = dot (e (X + φ)) (z + v)
    rw [hc]; simp only [dot, e, Complex.mul_re, Complex.mul_im, Real.cos_neg, Real.sin_neg, Real.cos_add, Real.sin_add]; ring
  | true =>
    refine ⟨((IsometryEquiv.addRight v).trans Complex.conjLIE.toIsometryEquiv).trans (rotation (Circle.exp X)).toIsometryEquiv, fun φ z ↦ ?_⟩
    change dot (e φ) (rotation (Circle.exp X) (Complex.conjLIE (z + v))) = dot (e (X - φ)) (z + v)
    rw [hc]; simp only [dot, e, Complex.mul_re, Complex.mul_im, Complex.conjLIE_apply, Complex.conj_re, Complex.conj_im, Real.cos_sub, Real.sin_sub]; ring

lemma sn_pos {k : ℕ} (h0 : 0 < k) (h1 : k < 1152) : 0 < sn k := by
  have hpi := Real.pi_pos
  have a : (0:ℝ) < k := by exact_mod_cast h0
  have b : (k:ℝ) < 1152 := by exact_mod_cast h1
  refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
  calc Real.pi / 1152 * k < Real.pi / 1152 * 1152 := by gcongr
    _ = Real.pi := by ring

/-- The normal of the cut from those of the sides. -/
lemma e_cut (X a b : ℝ) : Real.sin a • e (X + b) = Real.sin (a - b) • e X + Real.sin b • e (X + a) := by
  apply Complex.ext <;> simp only [e, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Real.cos_add, Real.sin_add, Real.sin_sub] <;> ring

lemma scale_sum {s : ℝ} (hs : s ≠ 0) (a b P Q R : ℝ) : s * (P + a / s * Q + b / s * R) = s * P + (a * Q + b * R) := by field_simp; ring
lemma scale_side {s : ℝ} (hs : s ≠ 0) (a b u v l : ℝ) : s * (a / s * u + b / s * v - l) = a * u + b * v - s * l := by field_simp

/-- If nothing stops `K` at the angle of `y` steps, a copy of it lies in the hexagon. -/
lemma fit {K : Set ℂ} (hK : IsCompact K) (θ : ℝ) (y : ℕ) (f : Bool) {h : ℕ → ℝ} (hh : ∀ n : ℕ, h n = supp K (e (θ + Real.pi / 1152 * n)))
    (O : Open h y (Step.t ⟨y, f, 0⟩) (Step.p ⟨y, f, 0⟩)) (hE : EE h y (Step.t ⟨y, f, 0⟩) (Step.p ⟨y, f, 0⟩) ≤ τ₁) (hF : FF h y (Step.t ⟨y, f, 0⟩) (Step.p ⟨y, f, 0⟩) ≤ τ₂) :
    ∃ G : ℂ ≃ᵢ ℂ, G '' K ⊆ hex := by
  have hpi := Real.pi_pos
  have A0 : 0 < sn 544 := sn_pos (by norm_num) (by norm_num)
  set X := θ + Real.pi / 1152 * y with hX
  set t := Step.t ⟨y, f, 0⟩ with ht
  set p := Step.p ⟨y, f, 0⟩ with hp
  have half : ∀ n : ℕ, h (n + 1152) = supp K (e (θ + Real.pi / 1152 * n + Real.pi)) := fun n ↦ by rw [hh]; congr 2; push_cast; ring
  -- the angles of the second side and of the cut
  have et : e (θ + Real.pi / 1152 * t) = e (on f X (Real.pi / 1152 * 544)) := by
    cases f with
    | false => congr 1; simp only [ht, Step.t, hX, on]; push_cast; ring
    | true => simp only [on]; rw [← e_period (X - Real.pi / 1152 * 544)]; congr 1; simp only [ht, Step.t, hX]; push_cast; ring
  have ep : e (θ + Real.pi / 1152 * p) = e (on f X (Real.pi / 1152 * 320)) := by
    cases f with
    | false => congr 1; simp only [hp, Step.p, hX, on]; push_cast; ring
    | true => simp only [on]; rw [← e_period (X - Real.pi / 1152 * 320)]; congr 1; simp only [hp, Step.p, hX]; push_cast; ring
  have s544 : Real.sin (Real.pi / 1152 * 544) = sn 544 := by rw [sn]; push_cast; rfl
  have s320 : Real.sin (Real.pi / 1152 * 320) = sn 320 := by rw [sn]; push_cast; rfl
  have s224 : Real.sin (Real.pi / 1152 * 544 - Real.pi / 1152 * 320) = sn 224 := by rw [sn]; congr 1; push_cast; ring
  have cut : e (θ + Real.pi / 1152 * p) = (sn 224 / sn 544) • e X + (sn 320 / sn 544) • e (θ + Real.pi / 1152 * t) := by
    have key : sn 544 • e (θ + Real.pi / 1152 * p) = sn 224 • e X + sn 320 • e (θ + Real.pi / 1152 * t) := by
      rw [et, ep]
      cases f with
      | false => simp only [on]; rw [← s544, ← s320, ← s224]; exact e_cut X _ _
      | true =>
        simp only [on]; have k := e_cut X (-(Real.pi / 1152 * 544)) (-(Real.pi / 1152 * 320))
        rw [show -(Real.pi / 1152 * 544) - -(Real.pi / 1152 * 320) = -(Real.pi / 1152 * 544 - Real.pi / 1152 * 320) by ring, Real.sin_neg, Real.sin_neg, Real.sin_neg, s544, s320, s224, ← sub_eq_add_neg, ← sub_eq_add_neg] at k
        have := congrArg Neg.neg k
        simpa only [neg_smul, neg_neg, neg_add] using this
    have := congrArg ((sn 544)⁻¹ • ·) key
    simp only [smul_add, smul_smul, inv_mul_cancel₀ A0.ne', one_smul] at this
    rw [this, div_eq_inv_mul (sn 224), div_eq_inv_mul (sn 320)]
  have hs : Real.sin (θ + Real.pi / 1152 * t - X) ≠ 0 := by
    cases f with
    | false => rw [show θ + Real.pi / 1152 * t - X = Real.pi / 1152 * 544 by simp only [ht, Step.t, hX]; push_cast; ring, s544]; exact A0.ne'
    | true =>
      rw [show θ + Real.pi / 1152 * t - X = 2 * Real.pi - Real.pi / 1152 * 544 by simp only [ht, Step.t, hX]; push_cast; ring, Real.sin_two_pi_sub, s544]
      exact neg_ne_zero.2 A0.ne'
  obtain ⟨O1, O2, O3⟩ := O
  simp only [wd] at O1 O2 O3
  simp only [EE] at hE; simp only [FF] at hF
  rw [half, hh] at O1 O2 O3
  rw [half, half, hh] at hE
  rw [half, hh y, hh t] at hF
  rw [τ₁] at hE; rw [τ₂] at hF
  obtain ⟨v, hv⟩ := shift_exists hK (w₁ := w₁) (w₂ := w₂) (lo := lo) (hi := hi) hs cut O1 O2 O3
    (le_of_mul_le_mul_left ((le_of_eq (scale_sum A0.ne' _ _ _ _ _)).trans hE) A0)
    (le_of_mul_le_mul_left ((le_of_eq (scale_sum A0.ne' _ _ _ _ _)).trans (hF.trans (le_of_eq (scale_side A0.ne' _ _ _ _ _).symm))) A0)
  obtain ⟨G, hG⟩ := exists_iso X f v
  refine ⟨G, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨a, b, c⟩ := hv z hz
  refine ⟨?_, ?_, ?_⟩
  · rw [hG]; have : on f X 0 = X := by cases f <;> simp [on]
    rw [this]; exact a
  · rw [hG, ← et]; exact b
  · rw [hG, ← ep]; exact c

lemma stopped_of_no_copy {K : Set ℂ} (hK : IsCompact K) (θ : ℝ) {h : ℕ → ℝ} (F : Facts h) (hh : ∀ n : ℕ, h n = supp K (e (θ + Real.pi / 1152 * n)))
    (no : ¬ ∃ G : ℂ ≃ᵢ ℂ, G '' K ⊆ hex) : Stopped h := by
  intro y f
  set t := Step.t ⟨y, f, 0⟩ with ht
  set p := Step.p ⟨y, f, 0⟩ with hp
  have t' : Step.t ⟨y + 1152, f, 0⟩ = t + 1152 := by cases f <;> simp only [ht, Step.t]
  have p' : Step.p ⟨y + 1152, f, 0⟩ = p + 1152 := by cases f <;> simp only [hp, Step.p]
  have per2 : ∀ n, h (n + 1152 + 1152) = h n := fun n ↦ by rw [show n + 1152 + 1152 = n + 2304 by ring, F.per]
  have wd' : ∀ n, wd h (n + 1152) = wd h n := fun n ↦ by simp only [wd]; rw [per2]; ring
  have n1 := fun O E1 E2 ↦ no (fit hK θ y f hh O E1 E2)
  have n2 := fun O E1 E2 ↦ no (fit hK θ (y + 1152) f hh O E1 E2)
  rw [t', p'] at n2
  have eE : EE h (y + 1152) (t + 1152) (p + 1152) = FF h y t p := by simp only [EE, FF]; rw [per2, per2]
  have eF : FF h (y + 1152) (t + 1152) (p + 1152) = EE h y t p := by simp only [EE, FF]; rw [per2]
  rw [eE, eF] at n2
  have o2 : Open h (y + 1152) (t + 1152) (p + 1152) = Open h y t p := by simp only [Open, wd']
  rw [o2] at n2
  by_cases a : w₁ < wd h y
  · exact ⟨0, by norm_num, a⟩
  by_cases b : w₂ < wd h t
  · exact ⟨1, by norm_num, b, not_lt.1 a⟩
  by_cases c : hi - lo < wd h p
  · exact ⟨2, by norm_num, c, not_lt.1 a, not_lt.1 b⟩
  have O : Open h y t p := ⟨not_lt.1 a, not_lt.1 b, not_lt.1 c⟩
  have T := τ_le
  by_cases d : τ₁ < EE h y t p
  · by_cases g : τ₁ < FF h y t p
    · exact ⟨3, by norm_num, d, g, O⟩
    · refine ⟨4, by norm_num, ?_, not_lt.1 g, O⟩
      by_contra! k; exact n2 O (not_lt.1 g) k
  · refine ⟨5, by norm_num, ?_, not_lt.1 d, O⟩
    by_contra! k; exact n1 O (not_lt.1 d) k

/-- If the empty path is closed, the hexagon is a cover. -/
theorem cover_of_closed (H : Closed []) : ConvexCover.IsConvexCover hex := by
  refine ⟨convex_hex, fun γ hγ ↦ ?_⟩
  obtain ⟨hc, h01, hv⟩ := hγ
  -- the curve is moved so that it passes through 0
  let δ : ℝ → ℂ := fun s ↦ γ s - γ 0
  have dc : ContinuousOn δ (Icc 0 1) := hc.sub continuousOn_const
  have d01 : δ 0 = δ 1 := by simp only [δ, h01]
  have dv : eVariationOn δ (Icc 0 1) ≤ 1 := by
    rw [← hv]; refine le_of_eq ?_; simp only [eVariationOn, δ, edist_sub_right]
  have d0 : δ 0 = 0 := sub_self _
  by_contra no
  obtain ⟨θ, F⟩ := facts_of_curve dc d01 dv d0
  refine H _ F (stopped_of_no_copy (isCompact_Icc.image_of_continuousOn dc) θ F (fun _ ↦ rfl) ?_) (by simp)
  rintro ⟨G, hG⟩
  refine no ⟨(IsometryEquiv.subRight (γ 0)).trans G, ?_⟩
  rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
  exact hG ⟨δ s, ⟨s, hs, rfl⟩, rfl⟩

end TwoCuts
