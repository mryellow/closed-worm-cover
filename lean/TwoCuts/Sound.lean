module

public import TwoCuts.Sums

@[expose] public section

/-! That the check of a leaf is right, and that of a part (`docs/0010` §8, §10). -/

open Finset
namespace TwoCuts

variable {h : ℕ → ℝ}

/-! ### The end of a leaf -/

lemma sum_every (P : ℝ) (f : ℕ → ℝ) (n : ℕ) : ∑ y ∈ range (n * 16), (if y % 16 = 0 then P else 0) * f y = P * ∑ j ∈ range n, f (16 * j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ (fun j ↦ f (16 * j)) n, mul_add, ← ih, Nat.succ_mul, Finset.sum_range_add]
    refine congrArg (∑ y ∈ range (n * 16), (if y % 16 = 0 then P else 0) * f y + ·) ?_
    rw [Finset.sum_eq_single 0]
    · rw [ite_eq_left (by omega), add_zero, mul_comm n 16]
    · intro j hj h0; rw [ite_eq_right, zero_mul]; have := Finset.mem_range.1 hj; omega
    · intro h; exact absurd (Finset.mem_range.2 (by norm_num)) h

/-- The weights at the places, all moved on by `k` places. -/
lemma rep_places (g : ℕ → ℕ) {k : ℕ} (hk : k ≤ 143) :
    Rep h ((∑ j ∈ range 144, g j * (BB ^ 16) ^ j) * BB ^ (16 * k)) (∑ j ∈ range 144, (g j : ℝ) * h (16 * (j + k))) (∑ j ∈ range 144, g j) := by
  rw [Finset.sum_mul]
  refine rep_sum 144 fun j hj ↦ ?_
  rw [mul_assoc, ← pow_mul, ← pow_add, ← mul_add]
  exact rep_pow (g j) (by omega)

lemma s16_eq : s16 = sine 16 := by have := others; simp only [Bool.and_eq_true, beq_iff_eq] at this; exact this.1.1.2
lemma s32_eq : s32 = sine 32 := by have := others; simp only [Bool.and_eq_true, beq_iff_eq] at this; exact this.1.2

theorem last_false (F : Facts h) {a : Sum} (I : Inv h a) (b w : ℕ) (H : last a (spread b 144 w 0 0) = true) : False := by
  obtain ⟨g, hg⟩ := spread_spec b 144 w 0 0
  rw [hg, zero_mul, zero_add, zero_add] at H
  set E := ∑ j ∈ range 144, g j * (BB ^ 16) ^ j with hE
  set t := ∑ j ∈ range 144, g j with ht
  obtain ⟨p, n, rp, rn, e, u⟩ := a
  obtain ⟨vp, vn, h1, h2, h3⟩ := I
  simp only at h1 h2 h3
  rw [last, Bool.and_eq_true, Bool.and_eq_true] at H
  obtain ⟨H1, H2, H3⟩ := H
  have l1 : u + t < 2 ^ 45 := Nat.le_of_ble_eq_true H1
  have l3 : rn + ((e + 2 * t) <<< 40) + bigP * bigM < rp := Nat.le_of_ble_eq_true H3
  rw [Nat.shiftLeft_eq] at l3
  have q1 : E <<< 219648 = E * BB ^ (16 * 143) := by rw [Nat.shiftLeft_eq, pow_split (show 219648 = 96 * (16 * 143) by norm_num)]
  have q2 : E <<< 1536 = E * BB ^ (16 * 1) := by rw [Nat.shiftLeft_eq, pow_split (show 1536 = 96 * (16 * 1) by norm_num)]
  have r0 := rep_places (h := h) g (show 0 ≤ 143 by norm_num); have r1 := rep_places (h := h) g (show 1 ≤ 143 by norm_num); have r2 := rep_places (h := h) g (le_refl 143)
  rw [← hE, ← ht] at r0 r1 r2
  rw [mul_zero, pow_zero, mul_one] at r0
  rw [← q2] at r1; rw [← q1] at r2
  have b1 : s16 < 2 ^ 48 := by rw [s16_eq]; exact sine_lt _
  have b2 : s32 < 2 ^ 48 := by rw [s32_eq]; exact sine_lt _
  have c1 := Nat.mul_le_mul_right t b1.le; have c2 := Nat.mul_le_mul_right t b2.le
  have RP := (h1.add ((r2.mul s16).add (r1.mul s16))).mono (show _ ≤ 3 * 2 ^ 48 * (u + t) by omega)
  have RN := (h2.add (r0.mul s32)).mono (show _ ≤ 3 * 2 ^ 48 * (u + t) by omega)
  obtain ⟨A, a1, a2, a3⟩ := fold_spec F.per RP (by simp only [BB]; omega)
  obtain ⟨C, d1, d2, d3⟩ := fold_spec F.per RN (by simp only [BB]; omega)
  have H2' : below (pk 2304 A) (pk 2304 C) = true := by rw [← a1, ← d1]; exact H2
  have le := fun y (hy : y < 2304) ↦ below_spec (fun y hy ↦ (a3 y hy).trans_lt (by omega)) (fun y hy ↦ (d3 y hy).trans_lt (by omega)) H2' hy
  have S1 : ∑ y ∈ range 2304, (A y : ℝ) * h y ≤ ∑ y ∈ range 2304, (C y : ℝ) * h y + bigP * ∑ j ∈ range 144, h (16 * j) := by
    have q := sum_every (bigP : ℝ) h 144
    rw [show 144 * 16 = 2304 by norm_num] at q
    rw [← q, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun y hy ↦ ?_
    rw [← add_mul]; refine mul_le_mul_of_nonneg_right ?_ (F.nonneg y)
    have := le y (Finset.mem_range.1 hy)
    have c : ((A y : ℕ) : ℝ) ≤ ((C y + if y % 16 = 0 then bigP else 0 : ℕ) : ℝ) := by exact_mod_cast this
    refine c.trans (le_of_eq ?_); push_cast; rfl
  rw [← a2, ← d2] at S1
  have S2 : (s32 : ℝ) * ∑ j ∈ range 144, (g j : ℝ) * h (16 * (j + 0)) ≤ s16 * ∑ j ∈ range 144, (g j : ℝ) * h (16 * (j + 143)) + s16 * ∑ j ∈ range 144, (g j : ℝ) * h (16 * (j + 1)) + 2 * t := by
    rw [ht, Nat.cast_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have k := conv_held F (y := 16 * (j + 143)) (a := 16) (b := 16) (by norm_num)
    rw [show 16 * (j + 143) + 16 = 16 * (j + 0) + 2304 by ring, F.per, show 16 * (j + 0) + 2304 + 16 = 16 * (j + 1) + 2304 by ring, F.per, show 16 + 16 = 32 by norm_num, ← s16_eq, ← s32_eq] at k
    have := mul_le_mul_of_nonneg_left k (Nat.cast_nonneg (g j) : (0:ℝ) ≤ g j)
    linarith
  have S3 := mul_le_mul_of_nonneg_left F.sum (Nat.cast_nonneg bigP : (0:ℝ) ≤ bigP)
  have L3 : (rn : ℝ) + (e + 2 * t) * 2 ^ 40 + bigP * bigM < rp := by exact_mod_cast l3
  have S4 : (2:ℝ) ^ 40 * (bigP * (bigM / 2 ^ 40)) = bigP * bigM := by field_simp
  have S5 := mul_le_mul_of_nonneg_left (S1.trans (add_le_add le_rfl S3)) (by positivity : (0:ℝ) ≤ 2 ^ 40)
  have S6 := mul_le_mul_of_nonneg_left S2 (by positivity : (0:ℝ) ≤ 2 ^ 40)
  linarith

theorem closed_leaf {l : List Step} {nr r ns s nd d b w : ℕ} (H : leafOk l nr r ns s nd d b w = true) : Closed l := fun _ F _ hl ↦
  last_false F (widths_inv F _ _ _ (convs_inv F _ _ _ (rows_inv F hl _ _ _ inv_zero))) b w H

/-- The check of a part proves that its path is closed. -/
theorem closed_of_check : ∀ (t : Tree) {l : List Step}, check t l = true → Closed l
  | .leaf _ _ _ _ _ _ _ _, _, H => closed_leaf H
  | .turn x f t0 t1 t2 t3 t4 t5, l, H => by
    have a : ∀ {p q : Bool}, Bool.and p q = true → p = true ∧ q = true := fun h ↦ (Bool.and_eq_true _ _).mp h
    obtain ⟨h0, H⟩ := a H; obtain ⟨h1, H⟩ := a H; obtain ⟨h2, H⟩ := a H; obtain ⟨h3, H⟩ := a H; obtain ⟨h4, h5⟩ := a H
    exact close_turn x f (closed_of_check t0 h0) (closed_of_check t1 h1) (closed_of_check t2 h2) (closed_of_check t3 h3) (closed_of_check t4 h4) (closed_of_check t5 h5)

end TwoCuts
