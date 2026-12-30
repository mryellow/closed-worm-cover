module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! Step 3 of Lemma 2 of `docs/0008` §5, for numbers. -/

open Set Finset
namespace SmallCover

/-- Step 3: a closed walk on the line that meets two values moves by at least twice their difference. -/
lemma closed_walk (b : ℕ → ℝ) (m : ℕ) (h0 : b m = b 0) {i j : ℕ} (hi : i ≤ m) (hj : j ≤ m) :
    2 * (b i - b j) ≤ ∑ k ∈ range m, |b (k + 1) - b k| := by
  wlog hij : i ≤ j generalizing b i j
  · have := this (fun k ↦ - b k) (by simp [h0]) hj hi (by omega)
    refine le_trans (le_of_eq (by ring)) (this.trans (le_of_eq ?_))
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← abs_neg]; congr 1; ring
  have d : ∀ {k l : ℕ}, k ≤ l → |b l - b k| ≤ ∑ n ∈ Finset.Ico k l, |b (n + 1) - b n| := by
    intro k l h
    rw [← Finset.sum_Ico_sub b h]; exact Finset.abs_sum_le_sum_abs _ _
  have s1 := Finset.sum_Ico_consecutive (fun n ↦ |b (n + 1) - b n|) (Nat.zero_le i) hij
  have s2 := Finset.sum_Ico_consecutive (fun n ↦ |b (n + 1) - b n|) (Nat.zero_le j) hj
  rw [Finset.range_eq_Ico, ← s2, ← s1]
  have d1 := d (Nat.zero_le i); have d2 := d hij; have d3 := d hj
  have := le_abs_self (b i - b 0); have := neg_abs_le (b j - b i); have := le_abs_self (b m - b j)
  linarith


end SmallCover
