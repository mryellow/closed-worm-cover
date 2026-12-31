module

public import FiveCircuits.Facts
public import TwoCuts.Sound

@[expose] public section

/-! That the check of a leaf is right, and that of a part (`docs/0012` §8, §10). The sums of convexities, of widths and of the weights at the places, and the last test, are proved right in `TwoCuts/Sums.lean` and `TwoCuts/Sound.lean`. -/

open Finset
namespace FiveCircuits
open TwoCuts (Rep Inv RowOk Facts term one Sum rep_term rep_wd wd one_le loop_inv inv_zero)

variable {h : ℕ → ℝ}

/-! ### A relation in whole numbers -/

/-- The left side of a relation, over 2^48, with the held sines. -/
noncomputable def held (h : ℕ → ℝ) (y t p r : ℕ) : ℕ → ℝ
  | 0 => 2 ^ 48 * wd h y
  | 1 => 2 ^ 48 * wd h t
  | 2 => cC * h y + (cB * h t + cA * h (r + 1152))
  | 3 => cD * h y + (cB * h p + cC * h (r + 1152))
  | 4 => cD * h (t + 1152) + (cC * h p + cB * h (r + 1152))
  | _ => cB * h (y + 1152) + (cC * h (t + 1152) + cA * h p)

lemma rep_three (per : ∀ y, h (y + 2304) = h y) (c y d z e u : ℕ) (H : c + (d + e) ≤ 3 * 2 ^ 48) :
    Rep h (three c y d z e u) (c * h y + (d * h z + e * h u)) (3 * 2 ^ 48) :=
  ((rep_term per c y).add ((rep_term per d z).add (rep_term per e u))).mono H
lemma rep_left (per : ∀ y, h (y + 2304) = h y) (y t p r : ℕ) : ∀ i, Rep h (left y t p r i) (held h y t p r i) (3 * 2 ^ 48)
  | 0 => rep_wd per y
  | 1 => rep_wd per t
  | 2 => rep_three per cC y cB t cA (r + 1152) (by unfold cA cB cC; norm_num)
  | 3 => rep_three per cD y cB p cC (r + 1152) (by unfold cB cC cD; norm_num)
  | 4 => rep_three per cD (t + 1152) cC p cB (r + 1152) (by unfold cB cC cD; norm_num)
  | _ + 5 => rep_three per cB (y + 1152) cC (t + 1152) cA p (by unfold cA cB cC; norm_num)
lemma stepLeft_eq (x : ℕ) (f : Bool) (i : ℕ) : stepLeft x f i = left x (turn₂ x f) (turn₃ x f) (turn₄ x f) i := by cases f <;> rfl

lemma held_err (F : Facts h) (y t p r : ℕ) : ∀ i, |2 ^ 48 * lhs h y t p r i - held h y t p r i| ≤ 3 / 2 := by
  have k : ∀ a b c : ℕ, |h a| + |h b| + |h c| ≤ 3 / 2 := fun a b c ↦ by
    rw [abs_of_nonneg (F.nonneg a), abs_of_nonneg (F.nonneg b), abs_of_nonneg (F.nonneg c)]
    linarith [F.half a, F.half b, F.half c]
  intro i
  match i with
  | 0 => rw [show (2:ℝ) ^ 48 * lhs h y t p r 0 - held h y t p r 0 = 0 from sub_self _, abs_zero]; norm_num
  | 1 => rw [show (2:ℝ) ^ 48 * lhs h y t p r 1 - held h y t p r 1 = 0 from sub_self _, abs_zero]; norm_num
  | 2 => exact (three_err cC_err cB_err cA_err _ _ _).trans (k _ _ _)
  | 3 => exact (three_err cD_err cB_err cC_err _ _ _).trans (k _ _ _)
  | 4 => exact (three_err cD_err cC_err cB_err _ _ _).trans (k _ _ _)
  | _ + 5 => exact (three_err cB_err cC_err cA_err _ _ _).trans (k _ _ _)

/-- The row of a relation that is broken, and that of one that is not. -/
lemma row_broken (F : Facts h) {x : ℕ} {f : Bool} {i : ℕ} (H : Broken h x f i) : (right i : ℝ) - 3 * 2 ^ 40 ≤ 2 ^ 40 * held h x (turn₂ x f) (turn₃ x f) (turn₄ x f) i := by
  have a := abs_le.1 (held_err F x (turn₂ x f) (turn₃ x f) (turn₄ x f) i); have b := abs_le.1 (right_err i)
  rw [Broken] at H; linarith [a.1, a.2, b.1, b.2]
lemma row_kept (F : Facts h) {x : ℕ} {f : Bool} {i : ℕ} (H : ¬ Broken h x f i) : 2 ^ 40 * held h x (turn₂ x f) (turn₃ x f) (turn₄ x f) i ≤ right i + 3 * 2 ^ 40 := by
  have a := abs_le.1 (held_err F x (turn₂ x f) (turn₃ x f) (turn₄ x f) i); have b := abs_le.1 (right_err i)
  rw [Broken, not_lt] at H; linarith [a.1, a.2, b.1, b.2]

/-! ### The rows of a leaf -/

lemma addRel_inv (F : Facts h) {a : Sum} (I : Inv h a) (q : Bool) (x : ℕ) (f : Bool) (i w : ℕ) (H : if q = true then Broken h x f i else ¬ Broken h x f i) : Inv h (addRel q x f i w a) := by
  obtain ⟨p, n, rp, rn, e, t⟩ := a
  obtain ⟨vp, vn, h1, h2, h3⟩ := I
  simp only at h1 h2 h3
  have T := (rep_left F.per x (turn₂ x f) (turn₃ x f) (turn₄ x f) i).mul w
  rw [← stepLeft_eq] at T
  have hw : (0:ℝ) ≤ w := Nat.cast_nonneg w
  cases q with
  | true =>
    refine ⟨vp + w * held h x (turn₂ x f) (turn₃ x f) (turn₄ x f) i, vn, (h1.add T).mono (le_of_eq (by change _ = 3 * 2 ^ 48 * (t + w); ring)), h2.mono (Nat.mul_le_mul_left _ (Nat.le_add_right t w)), ?_⟩
    have r := mul_le_mul_of_nonneg_left (row_broken F (by simpa using H)) hw
    change ((rp + w * right i : ℕ) : ℝ) - rn - 2 ^ 40 * ((e + 3 * w : ℕ) : ℝ) ≤ _
    push_cast; linarith
  | false =>
    refine ⟨vp, vn + w * held h x (turn₂ x f) (turn₃ x f) (turn₄ x f) i, h1.mono (Nat.mul_le_mul_left _ (Nat.le_add_right t w)), (h2.add T).mono (le_of_eq (by change _ = 3 * 2 ^ 48 * (t + w); ring)), ?_⟩
    have r := mul_le_mul_of_nonneg_left (row_kept F (by simpa using H)) hw
    change (rp : ℝ) - ((rn + w * right i : ℕ) : ℝ) - 2 ^ 40 * ((e + 3 * w : ℕ) : ℝ) ≤ _
    push_cast; linarith

lemma addStep_inv (F : Facts h) {a : Sum} (I : Inv h a) (j w : ℕ) {o : Option Step} (ho : ∀ s, o = some s → Holds h s) : Inv h (addStep j w a o) := by
  match o, j, ho with
  | none, _, _ => exact I
  | some ⟨x, f, k⟩, 0, ho => exact addRel_inv F I true x f k w (by simpa using (ho _ rfl).1)
  | some ⟨x, f, k⟩, i + 1, ho =>
    cases hb : Nat.blt i k with
    | false => simp only [addStep, hb]; exact I
    | true => simp only [addStep, hb]; exact addRel_inv F I false x f i w (by simpa using (ho _ rfl).2 i (Nat.le_of_ble_eq_true hb))

lemma addEnd_inv (F : Facts h) {m : ℕ} (E : Ends h m) {a : Sum} (I : Inv h a) (j w : ℕ) : Inv h (addEnd m j w a) := by
  cases hb : Nat.blt (Nat.div j 4) m with
  | false => simp only [addEnd, hb]; exact I
  | true => simp only [addEnd, hb]; exact addRel_inv F I false _ _ _ w (by simpa using E _ (Nat.le_of_ble_eq_true hb) _ _ (Nat.mul_mod_right 1152 _))

lemma nth_mem : ∀ (l : List Step) (n : ℕ) (s : Step), nth l n = some s → s ∈ l
  | [], _, _, h => by simp [nth] at h
  | a :: l, 0, s, h => by simp only [nth, Option.some.injEq] at h; rw [h]; exact List.mem_cons_self
  | a :: l, n + 1, s, h => List.mem_cons_of_mem _ (nth_mem l n s h)

lemma addRow_inv (F : Facts h) {m : ℕ} (E : Ends h m) {l : List Step} (hl : ∀ s ∈ l, Holds h s) {a : Sum} (I : Inv h a) (j s w : ℕ) : Inv h (addRow m l j s w a) := by
  cases hb : Nat.beq s 31 with
  | true => simp only [addRow, hb]; exact addEnd_inv F E I j w
  | false => simp only [addRow, hb]; exact addStep_inv F I j w fun q e ↦ hl q (nth_mem _ _ _ e)

lemma rows_inv (F : Facts h) {m : ℕ} (E : Ends h m) {l : List Step} (hl : ∀ s ∈ l, Holds h s) (n : ℕ) : ∀ r a, Inv h a → Inv h (rows m l n r a) := by
  unfold rows
  exact loop_inv (Inv h) (fun r ↦ Nat.shiftRight r 54) (fun r a ↦ addRow m l (Nat.mod r 32) (Nat.mod (Nat.shiftRight r 5) 32) (Nat.mod (Nat.shiftRight r 10) 17592186044416) a)
    (fun r _ I ↦ addRow_inv F E hl I _ _ _) n

/-! ### A leaf, and a part -/

theorem closed_leaf {m : ℕ} {l : List Step} {nr r ns s nd d b w : ℕ} (H : leafOk m l nr r ns s nd d b w = true) : Closed m l := fun _ F _ E hl ↦
  TwoCuts.last_false F (TwoCuts.widths_inv F _ _ _ (TwoCuts.convs_inv F _ _ _ (rows_inv F E hl _ _ _ inv_zero))) b w H

/-- The check of a part proves that its path is closed. -/
theorem closed_of_check {m : ℕ} : ∀ (t : Tree) {l : List Step}, check m t l = true → Closed m l
  | .out, _, H => close_out H
  | .leaf _ _ _ _ _ _ _ _, _, H => closed_leaf H
  | .turn x f t0 t1 t2 t3 t4 t5, l, H => by
    have a : ∀ {p q : Bool}, Bool.and p q = true → p = true ∧ q = true := fun h ↦ (Bool.and_eq_true _ _).mp h
    obtain ⟨h0, H⟩ := a H; obtain ⟨h1, H⟩ := a H; obtain ⟨h2, H⟩ := a H; obtain ⟨h3, H⟩ := a H; obtain ⟨h4, h5⟩ := a H
    exact close_turn x f (closed_of_check t0 h0) (closed_of_check t1 h1) (closed_of_check t2 h2) (closed_of_check t3 h3) (closed_of_check t4 h4) (closed_of_check t5 h5)

end FiveCircuits
