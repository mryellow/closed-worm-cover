module

public import FiveCircuits.Check
public import TwoCuts.Facts

@[expose] public section

/-! The six relations at an angle and a sign, what a step of a path says, and when a path is closed (`docs/0012` §3 to §7). The facts about h are those of `TwoCuts/Facts.lean`. Their bound on the least width is a little smaller than the first strip here, so it serves here too. -/

open Finset
namespace FiveCircuits
open TwoCuts (sn Facts sin_of_good good)

noncomputable def w₁ : ℝ := W1 / 2 ^ 40
noncomputable def w₂ : ℝ := W2 / 2 ^ 40
/-- The lines of the two cuts. -/
noncomputable def cc : ℝ := cCut / 2 ^ 40
noncomputable def dd : ℝ := dCut / 2 ^ 40

/-- The angles of the second side and of the two cuts. -/
def turn₂ (x : ℕ) : Bool → ℕ | false => x + 560 | true => x + 1744
def turn₃ (x : ℕ) : Bool → ℕ | false => x + 320 | true => x + 1984
def turn₄ (x : ℕ) : Bool → ℕ | false => x + 240 | true => x + 2064

/-- The two sides of a relation: 0 is W, and 1 to 5 are C₀ to C₄. -/
noncomputable def lhs (h : ℕ → ℝ) (y t p r : ℕ) : ℕ → ℝ
  | 0 => h y + h (y + 1152)
  | 1 => h t + h (t + 1152)
  | 2 => sn 320 * h y + (sn 240 * h t + sn 560 * h (r + 1152))
  | 3 => sn 80 * h y + (sn 240 * h p + sn 320 * h (r + 1152))
  | 4 => sn 80 * h (t + 1152) + (sn 320 * h p + sn 240 * h (r + 1152))
  | _ => sn 240 * h (y + 1152) + (sn 320 * h (t + 1152) + sn 560 * h p)
noncomputable def rhs : ℕ → ℝ
  | 0 => w₁
  | 1 => w₂
  | 2 => sn 320 * w₁ + (sn 240 * w₂ + sn 560 * -dd)
  | 3 => sn 80 * w₁ + (sn 240 * cc + sn 320 * -dd)
  | 4 => sn 80 * 0 + (sn 320 * cc + sn 240 * -dd)
  | _ => sn 240 * 0 + (sn 320 * 0 + sn 560 * cc)

/-- The relation `i` at the angle `x` and the sign is broken. -/
def Broken (h : ℕ → ℝ) (x : ℕ) (f : Bool) (i : ℕ) : Prop := rhs i < lhs h x (turn₂ x f) (turn₃ x f) (turn₄ x f) i
/-- What a step says: the relation of its child is broken, and those before it are not. -/
def Holds (h : ℕ → ℝ) (s : Step) : Prop := Broken h s.x s.neg s.k ∧ ∀ i < s.k, ¬ Broken h s.x s.neg i
/-- At each angle and sign one of the six children holds. -/
def Stopped (h : ℕ → ℝ) : Prop := ∀ x f, ∃ k < 6, Holds h ⟨x, f, k⟩
/-- At the four ends no relation before `m` is broken. -/
def Ends (h : ℕ → ℝ) (m : ℕ) : Prop := ∀ i < m, ∀ x f, x % 1152 = 0 → ¬ Broken h x f i

/-- No h has all of this and has the child of each step. -/
def Closed (m : ℕ) (l : List Step) : Prop := ∀ h, Facts h → Stopped h → Ends h m → (∀ s ∈ l, Holds h s) → False

theorem close_turn (x : ℕ) (f : Bool) {m : ℕ} {l : List Step} (h0 : Closed m (⟨x, f, 0⟩ :: l)) (h1 : Closed m (⟨x, f, 1⟩ :: l)) (h2 : Closed m (⟨x, f, 2⟩ :: l))
    (h3 : Closed m (⟨x, f, 3⟩ :: l)) (h4 : Closed m (⟨x, f, 4⟩ :: l)) (h5 : Closed m (⟨x, f, 5⟩ :: l)) : Closed m l := by
  intro h F H E hl
  obtain ⟨k, hk, hs⟩ := H x f
  have all : ∀ s ∈ (⟨x, f, k⟩ : Step) :: l, Holds h s := by
    intro s m; rcases List.mem_cons.1 m with e | m
    · rw [e]; exact hs
    · exact hl s m
  match k, hk with
  | 0, _ => exact h0 h F H E all
  | 1, _ => exact h1 h F H E all
  | 2, _ => exact h2 h F H E all
  | 3, _ => exact h3 h F H E all
  | 4, _ => exact h4 h F H E all
  | 5, _ => exact h5 h F H E all

/-! ### What a path rules out -/

variable {h : ℕ → ℝ}

/-- h is the same at angles that are the same mod 2304. -/
lemma same (per : ∀ y, h (y + 2304) = h y) {a b : ℕ} (e : a % 2304 = b % 2304) : h a = h b := by
  rw [← TwoCuts.per_mod per a, ← TwoCuts.per_mod per b, e]
lemma wd_same (per : ∀ y, h (y + 2304) = h y) {a b : ℕ} (e : a % 1152 = b % 1152) : h a + h (a + 1152) = h b + h (b + 1152) := by
  rcases (by omega : a % 2304 = b % 2304 ∨ a % 2304 = (b + 1152) % 2304) with q | q
  · rw [same per q, same per (show (a + 1152) % 2304 = (b + 1152) % 2304 by omega)]
  · rw [same per q, same per (show (a + 1152) % 2304 = b % 2304 by omega)]; ring

lemma seen_spec {x : ℕ} : ∀ {l : List Step}, seen x l = true → ∃ s ∈ l, 1 ≤ s.k ∧ s.x % 1152 = x % 1152
  | [], H => by simp [seen] at H
  | s :: l, H => by
    rw [seen, Bool.or_eq_true, Bool.and_eq_true] at H
    rcases H with ⟨a, b⟩ | H
    · exact ⟨s, List.mem_cons_self, Nat.le_of_ble_eq_true a, Nat.eq_of_beq_eq_true b⟩
    · obtain ⟨q, m, e⟩ := seen_spec H; exact ⟨q, List.mem_cons_of_mem _ m, e⟩

theorem close_out {m : ℕ} {l : List Step} (H : ruled m l = true) : Closed m l := by
  intro h F _ E hl
  match l, H, hl with
  | ⟨x, f, k⟩ :: l, H, hl =>
    have hs := hl _ List.mem_cons_self
    rw [ruled, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at H
    rcases H with ⟨a, b⟩ | ⟨a, b⟩
    · exact E k (Nat.le_of_ble_eq_true a) x f (Nat.eq_of_beq_eq_true b) hs.1
    · obtain ⟨q, mq, k1, e⟩ := seen_spec b
      have k0 : k = 0 := Nat.eq_of_beq_eq_true a
      subst k0
      have n := (hl q (List.mem_cons_of_mem _ mq)).2 0 (by omega)
      have y := hs.1
      simp only [Broken, lhs, rhs] at n y
      rw [wd_same F.per e] at n; exact n y

/-! ### Sines and right sides, held and true -/

theorem sines : (good 560 cA && good 240 cB && good 320 cC && good 80 cD) = true := by decide +kernel
lemma cA_err : |sn 560 * 2 ^ 48 - cA| ≤ 1 := sin_of_good (by have := sines; simp only [Bool.and_eq_true] at this; exact this.1.1.1)
lemma cB_err : |sn 240 * 2 ^ 48 - cB| ≤ 1 := sin_of_good (by have := sines; simp only [Bool.and_eq_true] at this; exact this.1.1.2)
lemma cC_err : |sn 320 * 2 ^ 48 - cC| ≤ 1 := sin_of_good (by have := sines; simp only [Bool.and_eq_true] at this; exact this.1.2)
lemma cD_err : |sn 80 * 2 ^ 48 - cD| ≤ 1 := sin_of_good (by have := sines; simp only [Bool.and_eq_true] at this; exact this.2)

/-- Three terms with held sines. -/
lemma three_err {s₁ s₂ s₃ c₁ c₂ c₃ : ℝ} (e1 : |s₁ * 2 ^ 48 - c₁| ≤ 1) (e2 : |s₂ * 2 ^ 48 - c₂| ≤ 1) (e3 : |s₃ * 2 ^ 48 - c₃| ≤ 1) (a b c : ℝ) :
    |2 ^ 48 * (s₁ * a + (s₂ * b + s₃ * c)) - (c₁ * a + (c₂ * b + c₃ * c))| ≤ |a| + |b| + |c| := by
  rw [show 2 ^ 48 * (s₁ * a + (s₂ * b + s₃ * c)) - (c₁ * a + (c₂ * b + c₃ * c)) = (s₁ * 2 ^ 48 - c₁) * a + (s₂ * 2 ^ 48 - c₂) * b + (s₃ * 2 ^ 48 - c₃) * c by ring]
  have k : ∀ d x : ℝ, |d| ≤ 1 → |d * x| ≤ |x| := fun d x hd ↦ by
    rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg x) hd
  exact (abs_add_three _ _ _).trans (add_le_add (add_le_add (k _ _ e1) (k _ _ e2)) (k _ _ e3))

/-- The held right sides are right to within 2^40, in units of 1/2^88. -/
lemma right_err : ∀ i, |2 ^ 88 * rhs i - right i| ≤ 2 ^ 40 := by
  have p1 : |w₁| = w₁ := abs_of_nonneg (by unfold w₁; positivity)
  have p2 : |w₂| = w₂ := abs_of_nonneg (by unfold w₂; positivity)
  have p3 : |cc| = cc := abs_of_nonneg (by unfold cc; positivity)
  have p4 : |(-dd)| = dd := by rw [abs_neg]; exact abs_of_nonneg (by unfold dd; positivity)
  have z : |(0:ℝ)| = 0 := abs_zero
  have up : ∀ {x y : ℝ} {n : ℕ} {q : ℝ}, |2 ^ 48 * x - y| ≤ q → q ≤ 1 → (n : ℝ) = 2 ^ 40 * y → |2 ^ 88 * x - n| ≤ 2 ^ 40 := fun {x y n q} a b e ↦ by
    rw [e, show (2:ℝ) ^ 88 * x - 2 ^ 40 * y = 2 ^ 40 * (2 ^ 48 * x - y) by ring, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 ^ 40)]
    exact mul_le_of_le_one_right (by positivity) (a.trans b)
  intro i
  match i with
  | 0 => rw [show (2:ℝ) ^ 88 * rhs 0 - right 0 = 0 by simp only [rhs, right, w₁, W1]; norm_num, abs_zero]; positivity
  | 1 => rw [show (2:ℝ) ^ 88 * rhs 1 - right 1 = 0 by simp only [rhs, right, w₂, W2]; norm_num, abs_zero]; positivity
  | 2 =>
    refine up (three_err cC_err cB_err cA_err w₁ w₂ (-dd)) ?_ ?_
    · rw [p1, p2, p4]; unfold w₁ w₂ dd W1 W2 dCut; norm_num
    · unfold right w₁ w₂ dd W1 W2 dCut cA cB cC; norm_num
  | 3 =>
    refine up (three_err cD_err cB_err cC_err w₁ cc (-dd)) ?_ ?_
    · rw [p1, p3, p4]; unfold w₁ cc dd W1 cCut dCut; norm_num
    · unfold right w₁ cc dd W1 cCut dCut cB cC cD; norm_num
  | 4 =>
    refine up (three_err cD_err cC_err cB_err 0 cc (-dd)) ?_ ?_
    · rw [z, p3, p4]; unfold cc dd cCut dCut; norm_num
    · unfold right cc dd cCut dCut cB cC; norm_num
  | _ + 5 =>
    refine up (three_err cB_err cC_err cA_err 0 0 cc) ?_ ?_
    · rw [z, p3]; unfold cc cCut; norm_num
    · unfold right cc cCut cA; norm_num

end FiveCircuits
