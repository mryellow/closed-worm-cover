module

public import ConvexCover.Sound

@[expose] public section

/-! From a list that passes the check to an area. -/

open MeasureTheory Set

namespace ConvexCover

noncomputable def den (z : Z) : ℝ := 1099511627776 + z 4 ^ 2

lemma den_pos (z : Z) : 0 < den z := by unfold den; positivity

/-- Where a followed point is. -/
noncomputable def pt (i : ℕ) (z : Z) : ℂ :=
  if i < 98 then ⟨px i + sg i * z 0, py i + sg i * z 1⟩
  else ⟨z 2 + ((1099511627776 - z 4 ^ 2) * px i - 2097152 * z 4 * py i) / den z,
    z 3 + ((1099511627776 - z 4 ^ 2) * py i + 2097152 * z 4 * px i) / den z⟩

lemma continuous_mk {X : Type*} [TopologicalSpace X] {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x ↦ (⟨f x, g x⟩ : ℂ) :=
  Complex.equivRealProdCLM.symm.continuous.comp (hf.prodMk hg)

lemma continuous_pt (i : ℕ) : Continuous (pt i) := by
  have hd : ∀ z : Z, den z ≠ 0 := fun z ↦ (den_pos z).ne'
  have hc : Continuous den := by unfold den; fun_prop
  unfold pt; split_ifs
  · exact continuous_mk (by fun_prop) (by fun_prop)
  · exact continuous_mk (by fun_prop (disch := exact hd _)) (by fun_prop (disch := exact hd _))

lemma edge_eval (i j : ℕ) (z : Z) : den z * cr (pt i z) (pt j z) = (edge i j).eval z := by
  have hd := (den_pos z).ne'
  have e : den z = 1099511627776 + z 4 ^ 2 := rfl
  by_cases hi : i < 98 <;> by_cases hj : j < 98 <;>
    simp only [pt, edge, hi, hj, ite_true, ite_false, F.eval, cr, i_mul, i_add, i_sub] <;> push_cast <;>
    field_simp <;> rw [e] <;> ring

lemma edge_plain {i j : ℕ} (hi : i < 98) (hj : j < 98) (z : Z) :
    cr (pt i z) (pt j z) = (edge i j).a0 + (edge i j).a1 * z 0 + (edge i j).a2 * z 1 := by
  simp only [pt, edge, hi, hj, ite_true, cr, i_mul, i_add, i_sub]; push_cast; ring

/-- The centre of a box. -/
def Bx.mid (b : Bx) : Z := ![b.c1, b.c2, b.c3, b.c4, b.u]

/-- A chain of followed points from `i` to `j`: every step turns the right way over the box, the cross products add up to `e / den`, and at the centre at
most `k` steps go up through the axis. -/
def Chain (b : Bx) (i j : ℕ) (e : Z → ℝ) (k : ℕ) : Prop :=
  ∃ (n : ℕ) (P : Z → ℕ → ℂ), (∀ z, P z 0 = pt i z) ∧ (∀ z, P z n = pt j z) ∧ (∀ m, Continuous fun z ↦ P z m) ∧
    (∀ m, ∃ l, ∀ z, P z m = pt l z) ∧ (∀ z, b.Mem z → ∀ m < n, 0 < cr (P z m) (P z (m + 1))) ∧
    (∀ z, den z * ∑ m ∈ Finset.range n, cr (P z m) (P z (m + 1)) = e z) ∧ ups (P b.mid) n ≤ k

variable {b : Bx} {i j l k k' : ℕ} {e e' : Z → ℝ}

lemma Chain.concat (h : Chain b i j e k) (h' : Chain b j l e' k') : Chain b i l (fun z ↦ e z + e' z) (k + k') := by
  obtain ⟨n, P, a1, a2, a3, a4, a5, a6, a7⟩ := h
  obtain ⟨n', P', a1', a2', a3', a4', a5', a6', a7'⟩ := h'
  let Q : Z → ℕ → ℂ := fun z m ↦ if m < n then P z m else P' z (m - n)
  have q1 : ∀ z, ∀ m ≤ n, Q z m = P z m := fun z m hm ↦ by
    rcases hm.lt_or_eq with h | rfl
    · simp only [Q, h, ite_true]
    · simp only [Q, lt_irrefl, ite_false, Nat.sub_self, a1', a2]
  have q2 : ∀ z m, Q z (n + m) = P' z m := fun z m ↦ by simp [Q]
  refine ⟨n + n', Q, fun z ↦ by rw [q1 z 0 (Nat.zero_le _), a1], fun z ↦ by rw [q2, a2'], fun m ↦ ?_, fun m ↦ ?_,
    fun z hz m hm ↦ ?_, fun z ↦ ?_, ?_⟩
  · by_cases h : m < n
    · simpa only [Q, h, ite_true] using a3 m
    · simpa only [Q, h, ite_false] using a3' (m - n)
  · by_cases h : m < n
    · simpa only [Q, h, ite_true] using a4 m
    · simpa only [Q, h, ite_false] using a4' (m - n)
  · by_cases h : m < n
    · rw [q1 z m h.le, q1 z (m + 1) h]; exact a5 z hz m h
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 h)
      rw [q2, add_assoc, q2]; exact a5' z hz r (by omega)
  · change _ = e z + e' z
    rw [Finset.sum_range_add, mul_add, ← a6, ← a6']
    congr 2
    · exact Finset.sum_congr rfl fun m hm ↦ by
        have := Finset.mem_range.1 hm; rw [q1 z m this.le, q1 z (m + 1) this]
    · exact Finset.sum_congr rfl fun m _ ↦ by rw [q2, add_assoc, q2]
  · unfold ups at a7 a7' ⊢
    rw [Finset.sum_range_add]
    refine add_le_add (le_trans (le_of_eq ?_) a7) (le_trans (le_of_eq ?_) a7')
    · exact Finset.sum_congr rfl fun m hm ↦ by
        have := Finset.mem_range.1 hm; rw [q1 _ m this.le, q1 _ (m + 1) this]
    · exact Finset.sum_congr rfl fun m _ ↦ by rw [q2, add_assoc, q2]

/-! ### The table of the disc -/

set_option maxRecDepth 100000 in
lemma table_step : ∀ m < 191, 0 < part (m + 1) - part m ∧
    px (m % 96) * py ((m + 1) % 96) - py (m % 96) * px ((m + 1) % 96) = part (m + 1) - part m := by decide +kernel

set_option maxRecDepth 100000 in
lemma table_below : ∀ m < 96, (py m < 0 ↔ 48 < m) := by decide +kernel

set_option maxRecDepth 100000 in
lemma table_in : ∀ m < 96, px m * px m + py m * py m ≤ 166886 * 166886 := by decide +kernel

lemma pt_disc {i : ℕ} (h : i < 96) (z : Z) : pt i z = ⟨px i, py i⟩ := by
  simp [pt, sg, h, show i < 98 by omega]

lemma chain_arc (hi : i < 96) (hj : j < 96) :
    Chain b i j (fun z ↦ den z * arc i j) (if i < j then 0 else 1) := by
  obtain ⟨n, hn, hn'⟩ : ∃ n, i + n = (if i < j then j else j + 96) ∧ i + n ≤ 191 :=
    ⟨(if i < j then j else j + 96) - i, by split_ifs <;> omega, by split_ifs <;> omega⟩
  have hc : ∀ m < n, ∀ z : Z, cr (pt ((i + m) % 96) z) (pt ((i + (m + 1)) % 96) z) = ((part (i + (m + 1)) - part (i + m) : Int) : ℝ) := by
    intro m hm z
    rw [pt_disc (Nat.mod_lt _ (by norm_num)), pt_disc (Nat.mod_lt _ (by norm_num)), ← add_assoc, ← (table_step (i + m) (by omega)).2]
    simp only [cr]; push_cast; rfl
  refine ⟨n, fun z m ↦ pt ((i + m) % 96) z, fun z ↦ by simp [Nat.mod_eq_of_lt hi], fun z ↦ ?_, fun m ↦ continuous_pt _,
    fun m ↦ ⟨_, fun _ ↦ rfl⟩, fun z _ m hm ↦ ?_, fun z ↦ ?_, ?_⟩
  · simp only [hn]; split_ifs <;> simp [Nat.mod_eq_of_lt hj]
  · simp only; rw [hc m hm]; exact_mod_cast (table_step (i + m) (by omega)).1
  · simp only; rw [Finset.sum_congr rfl fun m hm ↦ hc m (Finset.mem_range.1 hm) z]
    rw [← Int.cast_sum, Finset.sum_range_sub (fun m ↦ part (i + m)), hn, add_zero, arc]
  · unfold ups
    have key : ∀ m, m < n → ((pt ((i + m) % 96) b.mid).im < 0 ∧ 0 ≤ (pt ((i + (m + 1)) % 96) b.mid).im) → i + m = 95 := by
      intro m hm ⟨h1, h2⟩
      rw [pt_disc (Nat.mod_lt _ (by norm_num))] at h1 h2
      have h1' : py ((i + m) % 96) < 0 := by simpa using h1
      have h2' : ¬ py ((i + (m + 1)) % 96) < 0 := by push Not; simpa using h2
      rw [table_below _ (Nat.mod_lt _ (by norm_num))] at h1' h2'
      omega
    calc _ ≤ ∑ m ∈ Finset.range n, if m = 95 - i ∧ i + m = 95 then 1 else 0 := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          split_ifs with h1 h2 h2
          · exact le_rfl
          · exact absurd ⟨by have := key m (Finset.mem_range.1 hm) h1; omega, key m (Finset.mem_range.1 hm) h1⟩ h2
          · exact zero_le_one
          · exact le_rfl
      _ ≤ _ := by
          split_ifs with hij
          · refine (Finset.sum_eq_zero fun m hm ↦ ?_).le
            have := Finset.mem_range.1 hm
            rw [ite_eq_right]; rw [ite_eq_left hij] at hn; omega
          · refine (Finset.sum_le_sum (g := fun m ↦ if m = 95 - i then 1 else 0) fun m _ ↦ ?_).trans ?_
            · split_ifs <;> omega
            · rw [Finset.sum_ite_eq']; split_ifs <;> omega

lemma below_iff (b : Bx) (i : ℕ) : below b i = true ↔ (pt i b.mid).im < 0 := by
  unfold below
  by_cases h : i < 96
  · rw [ite_eq_left h, decide_eq_true_iff, pt_disc h, ← table_below i h]; simp
  by_cases h' : i < 98
  · rw [ite_eq_right h, ite_eq_left h', decide_eq_true_iff]
    have e : py i = 0 := by simp [py, h, h']
    simp [pt, h', e, sg, h, Bx.mid]
  · rw [ite_eq_right h, ite_eq_right h', decide_eq_true_iff]
    have hd := den_pos b.mid
    have e : ((height b i : Int) : ℝ) = den b.mid * (pt i b.mid).im := by
      simp only [height, i_mul, i_add, i_sub, N2, pt, h', ite_false]
      push_cast; field_simp; simp [den, Bx.mid]; ring
    rw [← Int.cast_lt (R := ℝ), e, Int.cast_zero]
    constructor
    · intro h; by_contra hh; push Not at hh; linarith [mul_nonneg hd.le hh]
    · intro h; exact mul_neg_of_pos_of_neg hd h

lemma turns_pos {z : Z} (hz : b.Mem z) (h : turns b i j (edge i j) = true) : 0 < cr (pt i z) (pt j z) := by
  unfold turns at h
  split_ifs at h with hij
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hij h
    rw [edge_plain hij.1 hij.2]
    have : (0 : ℝ) < ((edge i j).plain b : ℤ) := by exact_mod_cast h
    exact this.trans_le (plain_le _ hz)
  · simp only [decide_eq_true_eq] at h
    have : (0 : ℝ) < ((edge i j).lower b : ℤ) := by exact_mod_cast h
    have h2 := this.trans_le (lower_le _ hz)
    rw [← edge_eval] at h2
    exact (mul_pos_iff_of_pos_left (den_pos z)).1 h2

lemma chain_edge (h : turns b i j (edge i j) = true) :
    Chain b i j (edge i j).eval (if below b i && !below b j then 1 else 0) := by
  refine ⟨1, fun z m ↦ if m = 0 then pt i z else pt j z, fun z ↦ by simp, fun z ↦ by simp, fun m ↦ ?_, fun m ↦ ?_,
    fun z hz m hm ↦ ?_, fun z ↦ ?_, ?_⟩
  · by_cases hm : m = 0 <;> simp only [hm, ite_true, ite_false] <;> exact continuous_pt _
  · by_cases hm : m = 0
    · exact ⟨i, fun z ↦ by simp [hm]⟩
    · exact ⟨j, fun z ↦ by simp [hm]⟩
  · obtain rfl : m = 0 := by omega
    simpa using turns_pos hz h
  · simpa using edge_eval i j z
  · have h1 := below_iff b i; have h2 := below_iff b j
    simp only [ups, Finset.sum_range_one, ite_true, zero_add, one_ne_zero, ite_false]
    by_cases a : (pt i b.mid).im < 0 <;> by_cases c : (pt j b.mid).im < 0 <;> simp_all [not_le, not_lt]

lemma step_chain {f f' : F} (h : step b i j k f = some (k', f')) :
    ∃ e r, Chain b i j e r ∧ k' = k + r ∧ ∀ z, f'.eval z = f.eval z + e z := by
  unfold step at h
  split_ifs at h with h1 h2 h3 h4
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨_, _, chain_arc h1.1 h1.2, by simp [h2], fun z ↦ ?_⟩
    simp only [F.eval, i_add, den]; push_cast; ring
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨_, _, chain_arc h1.1 h1.2, by simp [h2], fun z ↦ ?_⟩
    simp only [F.eval, i_add, den]; push_cast; ring
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨_, _, chain_edge h3, by simp [h4], fun z ↦ eval_add _ _ z⟩
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨_, _, chain_edge h3, by simp [h4], fun z ↦ eval_add _ _ z⟩

lemma walk_chain {first : ℕ} (l : List ℕ) : ∀ {i k : ℕ} {f g : F}, walk b first i l k f = some g →
    ∃ e r, Chain b i first e r ∧ k + r ≤ 1 ∧ ∀ z, g.eval z = f.eval z + e z := by
  induction l with
  | nil =>
    intro i k f g h
    unfold walk at h
    split at h
    · simp at h
    · rename_i k' f' hs
      split_ifs at h with hk
      obtain ⟨e, r, hc, rfl, he⟩ := step_chain hs
      simp only [Option.some.injEq] at h; subst h
      exact ⟨e, r, hc, hk, he⟩
  | cons j l ih =>
    intro i k f g h
    unfold walk at h
    split at h
    · simp at h
    · rename_i k' f' hs
      obtain ⟨e, r, hc, rfl, he⟩ := step_chain hs
      obtain ⟨e', r', hc', hr, he'⟩ := ih h
      exact ⟨_, _, hc.concat hc', by omega, fun z ↦ by rw [he', he]; ring⟩

lemma mid_mem {z : Z} (hz : b.Mem z) : b.Mem b.mid := by
  constructor <;> simp [Bx.mid]
  · exact_mod_cast (abs_nonneg _).trans hz.m0
  · exact_mod_cast (abs_nonneg _).trans hz.m1
  · exact_mod_cast (abs_nonneg _).trans hz.m2
  · exact_mod_cast (abs_nonneg _).trans hz.m3
  · exact_mod_cast (abs_nonneg _).trans hz.m4

lemma preconnected (b : Bx) : IsPreconnected {z | b.Mem z} := by
  have : {z | b.Mem z} = Icc ![(b.c1 - b.h1 : ℝ), b.c2 - b.h2, b.c3 - b.h3, b.c4 - b.h4, b.u - b.w]
      ![(b.c1 + b.h1 : ℝ), b.c2 + b.h2, b.c3 + b.h3, b.c4 + b.h4, b.u + b.w] := by
    ext z
    simp only [mem_ofPred_eq, mem_Icc, Pi.le_def, Fin.forall_fin_succ]
    constructor
    · rintro ⟨h0, h1, h2, h3, h4⟩
      rw [abs_le] at h0 h1 h2 h3 h4
      simp; refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
    · intro h; simp at h
      obtain ⟨⟨a0, a1, a2, a3, a4⟩, b0, b1, b2, b3, b4⟩ := h
      constructor <;> rw [abs_le] <;> constructor <;> linarith
  rw [this]; exact (convex_Icc _ _).isPreconnected

/-- `S` holds 0 and every followed point. -/
structure Holds (S : Set ℂ) (z : Z) : Prop where
  convex : Convex ℝ S
  zero : (0 : ℂ) ∈ S
  mem : ∀ i, pt i z ∈ S

lemma chain_area {S : Set ℂ} {z : Z} (hz : b.Mem z) (hS : Holds S z) (hf : volume S ≠ ⊤) (h : Chain b i i e 1) :
    e z ≤ den z * (2 * (volume S).toReal) := by
  obtain ⟨n, P, a1, a2, a3, a4, a5, a6, a7⟩ := h
  have hw := turned_le (preconnected b) (P := P) (n := n) (fun m _ ↦ (a3 m).continuousOn) a5
    (fun z _ ↦ by rw [a1, a2]) (mid_mem hz) a7 hz
  have ha := area_le (p := P z) (n := n) hS.convex hS.zero (fun m _ ↦ by obtain ⟨l, hl⟩ := a4 m; rw [hl]; exact hS.mem l) (a5 z hz) hw
  rw [← a6]
  refine mul_le_mul_of_nonneg_left ?_ (den_pos z).le
  have := ENNReal.toReal_mono hf ha
  rw [ENNReal.toReal_ofReal (div_nonneg (Finset.sum_nonneg fun m hm ↦ (a5 z hz m (Finset.mem_range.1 hm)).le) two_pos.le)] at this
  linarith

lemma sum_area {S : Set ℂ} {z : Z} (hz : b.Mem z) (hS : Holds S z) (hf : volume S ≠ ⊤) (l : List (ℕ × List ℕ)) :
    ∀ {w : ℕ} {f g : F}, sum b l w f = some g → f.eval z ≤ w * (den z * (2 * (volume S).toReal)) →
      g.eval z ≤ 65536 * (den z * (2 * (volume S).toReal)) := by
  induction l with
  | nil =>
    intro w f g h hw
    unfold sum at h
    split_ifs at h with hk
    simp only [Option.some.injEq] at h; subst h
    have : w = 65536 := by simpa using hk
    subst this; exact_mod_cast hw
  | cons p r ih =>
    intro w f g h hw
    obtain ⟨n, _ | ⟨i, l⟩⟩ := p
    · simp [sum] at h
    · unfold sum at h
      split at h
      · simp at h
      · rename_i g' hs
        obtain ⟨e, r', hc, hr, he⟩ := walk_chain l hs
        refine ih h ?_
        have hc' : Chain b i i e 1 := by
          obtain ⟨n, P, a1, a2, a3, a4, a5, a6, a7⟩ := hc; exact ⟨n, P, a1, a2, a3, a4, a5, a6, a7.trans (by omega)⟩
        have := chain_area hz hS hf hc'
        rw [eval_add, eval_smul, he, eval_zero, zero_add]; push_cast; rw [add_mul]
        exact add_le_add hw (mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _))

/-- Every convex set that holds the followed points somewhere in the box has area more than 0.1004. -/
def Covered (b : Bx) : Prop := ∀ z, b.Mem z → ∀ S, Holds S z → ENNReal.ofReal (0.1004 * 1099511627776) < volume S

lemma closed_covered {l : List (ℕ × List ℕ)} (h : closed b l = true) : Covered b := by
  intro z hz S hS
  by_cases hf : volume S = ⊤
  · rw [hf]; exact ENNReal.ofReal_lt_top
  rw [ENNReal.ofReal_lt_iff_lt_toReal (by norm_num) hf]
  unfold closed at h
  split at h
  · simp at h
  · rename_i f hs
    have h1 := sum_area hz hS hf l hs (by simp [eval_zero])
    simp only [decide_eq_true_eq] at h
    have h2 : (0 : ℝ) < (F.lower { f with a0 := Int.sub f.a0 target } b : ℤ) := by exact_mod_cast h
    have h3 := h2.trans_le (lower_le _ hz)
    have h4 : F.eval { f with a0 := Int.sub f.a0 target } z = f.eval z - den z * target := by
      simp only [F.eval, i_sub, den]; push_cast; ring
    rw [h4] at h3
    have h5 : 0 < den z * (65536 * (2 * (volume S).toReal) - target) := by linarith
    have h6 := (mul_pos_iff_of_pos_left (den_pos z)).1 h5
    have h7 : (65536 * 2 * (0.1004 * 1099511627776) : ℝ) ≤ target := by norm_num [target]
    linarith

lemma half_eq {h h' : Int} (e : half h = some h') : h = 2 * h' := by
  unfold half at e; split_ifs at e with c
  simp only [Option.some.injEq, beq_iff_eq] at e c; omega

lemma split_abs {x c : ℝ} {h h' : Int} (e : h = 2 * h') (m : |x - c| ≤ h) : |x - (c - h')| ≤ h' ∨ |x - (c + h')| ≤ h' := by
  subst e; push_cast at m; rw [abs_le] at m
  rcases le_total x c with a | a
  · left; rw [abs_le]; constructor <;> linarith
  · right; rw [abs_le]; constructor <;> linarith

lemma halve_mem {b₁ b₂ : Bx} (h : b.halve i = some (b₁, b₂)) {z : Z} (hz : b.Mem z) : b₁.Mem z ∨ b₂.Mem z := by
  obtain ⟨m0, m1, m2, m3, m4⟩ := hz
  unfold Bx.halve at h
  split at h <;> simp only [Option.map_eq_some_iff, Prod.mk.injEq, reduceCtorEq] at h
  · obtain ⟨h', e, rfl, rfl⟩ := h
    exact (split_abs (half_eq e) m0).imp (fun m ↦ ⟨by push_cast; exact m, m1, m2, m3, m4⟩) fun m ↦ ⟨by push_cast; exact m, m1, m2, m3, m4⟩
  · obtain ⟨h', e, rfl, rfl⟩ := h
    exact (split_abs (half_eq e) m1).imp (fun m ↦ ⟨m0, by push_cast; exact m, m2, m3, m4⟩) fun m ↦ ⟨m0, by push_cast; exact m, m2, m3, m4⟩
  · obtain ⟨h', e, rfl, rfl⟩ := h
    exact (split_abs (half_eq e) m2).imp (fun m ↦ ⟨m0, m1, by push_cast; exact m, m3, m4⟩) fun m ↦ ⟨m0, m1, by push_cast; exact m, m3, m4⟩
  · obtain ⟨h', e, rfl, rfl⟩ := h
    exact (split_abs (half_eq e) m3).imp (fun m ↦ ⟨m0, m1, m2, by push_cast; exact m, m4⟩) fun m ↦ ⟨m0, m1, m2, by push_cast; exact m, m4⟩
  · obtain ⟨h', e, rfl, rfl⟩ := h
    exact (split_abs (half_eq e) m4).imp (fun m ↦ ⟨m0, m1, m2, m3, by push_cast; exact m⟩) fun m ↦ ⟨m0, m1, m2, m3, by push_cast; exact m⟩

lemma covered_of_halve {b₁ b₂ : Bx} (h : b.halve i = some (b₁, b₂)) (h₁ : Covered b₁) (h₂ : Covered b₂) : Covered b :=
  fun z hz S hS ↦ (halve_mem h hz).elim (fun m ↦ h₁ z m S hS) fun m ↦ h₂ z m S hS

/-- **A certificate that passes proves the bound over its box.** -/
theorem check_covered (T : Tree) : ∀ {b : Bx}, check T b = true → Covered b := by
  induction T with
  | shut l => intro b h; exact closed_covered h
  | cut i l r ihl ihr =>
    intro b h
    unfold check at h
    split at h
    · simp at h
    · rename_i b₁ b₂ hh
      rw [Bool.and_eq_true] at h
      exact covered_of_halve hh (ihl h.1) (ihr h.2)

end ConvexCover
