module

public import SmallCover.Round
public import SmallCover.Walk
public import SmallCover.Mean

@[expose] public section

/-! Lemma 2 of `docs/0008` §5. -/

open Set Finset
namespace SmallCover

/-- Steps 2 to 4: the outermost points in order of angle make a closed polygon no longer than any closed curve through them. -/
lemma outer_polygon {γ : ℝ → ℂ} (h01 : γ 0 = γ 1) {L : ℝ} (hL : 0 ≤ L)
    (hv : eVariationOn γ (Icc 0 1) ≤ ENNReal.ofReal L) {p : ℝ → ℂ} (hp : Outer p) (per : ∀ s, p (s + 2 * Real.pi) = p s)
    (T : Finset ℝ) (hT : ∀ t ∈ T, t ∈ Icc (0:ℝ) 1) (hpT : ∀ s, ∃ t ∈ T, p s = γ t)
    (n : ℕ) (θ : ℕ → ℝ) (hθ : MonotoneOn θ (Set.Iic n)) (hn : θ n = θ 0 + 2 * Real.pi) :
    ∑ k ∈ range n, ‖p (θ (k + 1)) - p (θ k)‖ ≤ L := by
  -- the inscribed polygon with corners at all times in T
  obtain ⟨m, u, um, u0, u1, uI, uT⟩ : ∃ (m : ℕ) (u : ℕ → ℝ), MonotoneOn u (Set.Iic m) ∧ u 0 = 0 ∧ u m = 1 ∧
      (∀ i ≤ m, u i ∈ Icc (0:ℝ) 1) ∧ ∀ t ∈ T, ∃ i ≤ m, u i = t := by
    let S : Finset ℝ := insert 0 (insert 1 T)
    have hS : ∀ t ∈ S, t ∈ Icc (0:ℝ) 1 := by
      intro t ht; simp only [S, Finset.mem_insert] at ht
      rcases ht with rfl | rfl | ht
      · simp
      · simp
      · exact hT t ht
    have hc : 0 < S.card := Finset.card_pos.2 ⟨0, by simp [S]⟩
    let g := S.orderEmbOfFin rfl
    have gS : ∀ i, g i ∈ S := fun i ↦ S.orderEmbOfFin_mem rfl i
    have onto : ∀ t ∈ S, ∃ i, g i = t := by
      intro t ht
      have : t ∈ Set.range g := by rw [Finset.range_orderEmbOfFin]; exact ht
      exact this
    let u : ℕ → ℝ := fun i ↦ if h : i < S.card then g ⟨i, h⟩ else 1
    have uu : ∀ (i : Fin S.card), u i = g i := fun i ↦ by simp [u]
    refine ⟨S.card - 1, u, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi j hj hij
      simp only [Set.mem_Iic] at hi hj
      have hi' : i < S.card := by omega
      have hj' : j < S.card := by omega
      simp only [u, hi', hj', dite_eq_left]; exact g.monotone hij
    · obtain ⟨i, hi⟩ := onto 0 (by simp [S])
      have h1 : g ⟨0, hc⟩ ≤ g i := g.monotone (Fin.mk_le_of_le_val (Nat.zero_le _))
      have h2 := (hS _ (gS ⟨0, hc⟩)).1
      have : u 0 = g ⟨0, hc⟩ := uu ⟨0, hc⟩
      rw [this]; linarith
    · obtain ⟨i, hi⟩ := onto 1 (by simp [S])
      have h1 : g i ≤ g ⟨S.card - 1, by omega⟩ := g.monotone (by rw [Fin.le_def]; have := i.2; simp only; omega)
      have h2 := (hS _ (gS ⟨S.card - 1, by omega⟩)).2
      have : u (S.card - 1) = g ⟨S.card - 1, by omega⟩ := uu ⟨S.card - 1, by omega⟩
      rw [this]; linarith
    · intro i hi
      have hi' : i < S.card := by omega
      have : u i = g ⟨i, hi'⟩ := uu ⟨i, hi'⟩
      rw [this]; exact hS _ (gS _)
    · intro t ht
      obtain ⟨i, hi⟩ := onto t (by simp [S, ht])
      exact ⟨i, by have := i.2; omega, by rw [uu, hi]⟩
  have len : ∑ i ∈ range m, ‖γ (u (i + 1)) - γ (u i)‖ ≤ L := by
    have h := (eVariationOn.sum_le_of_monotoneOn_Iic (f := γ) (s := Icc 0 1) um (fun i hi ↦ uI i hi)).trans hv
    simp only [edist_dist, dist_eq_norm] at h
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ norm_nonneg _)] at h
    exact (ENNReal.ofReal_le_ofReal_iff hL).1 h
  refine le_trans ?_ len
  -- in each direction
  have dir : ∀ φ, ∑ k ∈ range n, |dot (e φ) (p (θ (k + 1)) - p (θ k))| ≤ ∑ i ∈ range m, |dot (e φ) (γ (u (i + 1)) - γ (u i))| := by
    intro φ
    obtain ⟨y, z, hyz, h⟩ := once_round hp per (θ 0) φ
    have h1 := (eVariationOn.sum_le_of_monotoneOn_Iic (f := fun t ↦ dot (e φ) (p t)) (s := Icc (θ 0) (θ 0 + 2 * Real.pi)) hθ
      (fun i hi ↦ ⟨hθ (by simp) hi (Nat.zero_le _), hn ▸ hθ hi (by simp) hi⟩)).trans h
    simp only [edist_dist, Real.dist_eq] at h1
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ abs_nonneg _)] at h1
    obtain ⟨ty, hty, ey⟩ := hpT y; obtain ⟨tz, htz, ez⟩ := hpT z
    obtain ⟨i, hi, ei⟩ := uT ty hty; obtain ⟨j, hj, ej⟩ := uT tz htz
    have w := closed_walk (fun k ↦ dot (e φ) (γ (u k))) m (by simp only [u0, u1, h01]) hi hj
    simp only [dot_sub]
    simp only [ei, ej, ← ey, ← ez] at w
    refine le_trans ?_ w
    exact (ENNReal.ofReal_le_ofReal_iff (by linarith)).1 h1
  have int : ∀ (N : ℕ) (g : ℕ → ℂ), ∫ t in (0:ℝ)..2 * Real.pi, ∑ k ∈ range N, |dot (e t) (g k)| = (∑ k ∈ range N, ‖g k‖) * meanCos := by
    intro N g
    rw [intervalIntegral.integral_finsetSum, Finset.sum_mul]
    · simp only [mean_dot]
    · intro k _; apply Continuous.intervalIntegrable; unfold dot e; fun_prop
  refine le_of_mul_le_mul_right ?_ meanCos_pos
  rw [← int n fun k ↦ p (θ (k + 1)) - p (θ k), ← int m fun i ↦ γ (u (i + 1)) - γ (u i)]
  apply intervalIntegral.integral_mono_on (by positivity)
  · apply Continuous.intervalIntegrable; unfold dot e; fun_prop
  · apply Continuous.intervalIntegrable; unfold dot e; fun_prop
  · intro t _; exact dir t

/-- Step 1: summation by parts. -/
lemma by_parts (v p : ℕ → ℂ) (z : ℂ) (n : ℕ) :
    ∑ k ∈ range n, dot (v k) (p k) = ∑ k ∈ range n, dot (∑ i ∈ range (k + 1), v i - z) (p k - p (k + 1))
      + dot (∑ i ∈ range n, v i - z) (p n) + dot z (p 0) := by
  induction n with
  | zero => simp [dot]; ring
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ _ n]
    have : v n = ∑ i ∈ range (n + 1), v i - ∑ i ∈ range n, v i := by rw [Finset.sum_range_succ]; ring
    rw [this]; simp only [dot_sub, sub_dot]; ring

/-- Lemma 2. The `v k`, in order of angle once round, add to 0, and their partial sums lie in a disc of radius `R`. Then a closed curve of length at most `L`
has `Σ h(v k) ≤ R L`, where `h` is its support function. -/
theorem forced_length {γ : ℝ → ℂ} (hc : ContinuousOn γ (Icc 0 1)) (h01 : γ 0 = γ 1) {L : ℝ} (hL : 0 ≤ L)
    (hv : eVariationOn γ (Icc 0 1) ≤ ENNReal.ofReal L) (n : ℕ) (v : ℕ → ℂ) (θ r : ℕ → ℝ) (hθ : MonotoneOn θ (Set.Iic n))
    (hn : θ n = θ 0 + 2 * Real.pi) (hr : ∀ k < n, 0 ≤ r k) (hvk : ∀ k < n, v k = r k • e (θ k)) (h0 : ∑ k ∈ range n, v k = 0)
    (z : ℂ) (R : ℝ) (hR : ∀ k < n, ‖∑ i ∈ range (k + 1), v i - z‖ ≤ R) :
    ∑ k ∈ range n, supp (γ '' Icc 0 1) (v k) ≤ R * L := by
  have hpi := Real.pi_pos
  have npos : 0 < n := by rcases Nat.eq_zero_or_pos n with rfl | h; · linarith
                          · exact h
  have hK : IsCompact (γ '' Icc 0 1) := isCompact_Icc.image_of_continuousOn hc
  have att : ∀ w : ℂ, ∃ t ∈ Icc (0:ℝ) 1, dot w (γ t) = supp (γ '' Icc 0 1) w := by
    intro w
    obtain ⟨x, ⟨t, ht, rfl⟩, h, -⟩ := hK.exists_sSup_image_eq_and_ge ⟨γ 0, 0, by simp, rfl⟩ (continuous_dot w).continuousOn
    exact ⟨t, ht, h.symm⟩
  choose τ hτ eτ using att
  let T : Finset ℝ := (range n).image fun k ↦ τ (v k)
  have Tne : T.Nonempty := ⟨τ (v 0), Finset.mem_image.2 ⟨0, by simpa using npos, rfl⟩⟩
  have mx : ∀ w : ℂ, ∃ t ∈ T, ∀ s ∈ T, dot w (γ s) ≤ dot w (γ t) := fun w ↦ T.exists_max_image (fun s ↦ dot w (γ s)) Tne
  choose σ hσ mσ using mx
  let p : ℝ → ℂ := fun s ↦ γ (σ (e s))
  have hp : Outer p := fun s t ↦ mσ (e s) _ (hσ (e t))
  have per : ∀ s, p (s + 2 * Real.pi) = p s := fun s ↦ by simp only [p, e_period]
  have poly := outer_polygon h01 hL hv hp per T (by
    intro t ht; obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 ht; exact hτ _) (fun s ↦ ⟨_, hσ (e s), rfl⟩) n θ hθ hn
  have R0 : 0 ≤ R := (norm_nonneg _).trans (hR 0 npos)
  calc ∑ k ∈ range n, supp (γ '' Icc 0 1) (v k) ≤ ∑ k ∈ range n, dot (v k) (p (θ k)) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hk' := Finset.mem_range.1 hk
        rw [← eτ, hvk k hk', smul_dot, smul_dot]
        refine mul_le_mul_of_nonneg_left ?_ (hr k hk')
        rw [← hvk k hk']; exact mσ _ _ (Finset.mem_image.2 ⟨k, hk, rfl⟩)
    _ = ∑ k ∈ range n, dot (∑ i ∈ range (k + 1), v i - z) (p (θ k) - p (θ (k + 1))) := by
        rw [by_parts v (fun k ↦ p (θ k)) z n, h0, hn, per, zero_sub, neg_dot]; ring
    _ ≤ ∑ k ∈ range n, R * ‖p (θ (k + 1)) - p (θ k)‖ := by
        refine Finset.sum_le_sum fun k hk ↦ (dot_le _ _).trans ?_
        rw [norm_sub_rev (p (θ k))]
        exact mul_le_mul_of_nonneg_right (hR k (Finset.mem_range.1 hk)) (norm_nonneg _)
    _ = R * ∑ k ∈ range n, ‖p (θ (k + 1)) - p (θ k)‖ := by rw [Finset.mul_sum]
    _ ≤ R * L := mul_le_mul_of_nonneg_left poly R0

end SmallCover
