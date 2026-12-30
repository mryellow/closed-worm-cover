module

public import TwoCuts.Pack
public import TwoCuts.Sines

@[expose] public section

/-! What is known of the support function h, what a step of a path says, and when a path is closed (`docs/0010` §4 to §7). -/

open Finset
namespace TwoCuts

/-- The sine of `k` steps. -/
noncomputable def sn (k : ℕ) : ℝ := Real.sin (Real.pi / 1152 * k)

noncomputable def w₁ : ℝ := W1 / 2 ^ 40
noncomputable def w₂ : ℝ := W2 / 2 ^ 40
noncomputable def lo : ℝ := cLo / 2 ^ 40
noncomputable def hi : ℝ := cHi / 2 ^ 40
noncomputable def τ₁ : ℝ := sn 544 * hi
noncomputable def τ₂ : ℝ := sn 224 * w₁ + sn 320 * w₂ - sn 544 * lo

/-- F1, F2 where the two steps are at most 32 together, which is all that the check uses, F4 and F5, and that W fails at the start. -/
structure Facts (h : ℕ → ℝ) : Prop where
  per : ∀ y, h (y + 2304) = h y
  nonneg : ∀ y, 0 ≤ h y
  half : ∀ y, h y ≤ 1 / 2
  conv : ∀ y a b, a + b ≤ 32 → h (y + a) * sn (a + b) ≤ h y * sn b + h (y + a + b) * sn a
  sum : ∑ j ∈ range 144, h (16 * j) ≤ bigM / 2 ^ 40
  width : ∀ j, h 0 + h 1152 ≤ h (16 * j) + h (16 * j + 1152)
  first : h 0 + h 1152 ≤ w₁

/-- The angles of the second side and of the cut. -/
def Step.t (s : Step) : ℕ := match s.neg with | false => s.x + 544 | true => s.x + 1760
def Step.p (s : Step) : ℕ := match s.neg with | false => s.x + 320 | true => s.x + 1984

def wd (h : ℕ → ℝ) (y : ℕ) : ℝ := h y + h (y + 1152)
noncomputable def EE (h : ℕ → ℝ) (y t p : ℕ) : ℝ := sn 544 * h p + (sn 224 * h (y + 1152) + sn 320 * h (t + 1152))
noncomputable def FF (h : ℕ → ℝ) (y t p : ℕ) : ℝ := sn 544 * h (p + 1152) + (sn 224 * h y + sn 320 * h t)
/-- None of W, H and V. -/
def Open (h : ℕ → ℝ) (y t p : ℕ) : Prop := wd h y ≤ w₁ ∧ wd h t ≤ w₂ ∧ wd h p ≤ hi - lo

/-- What the child `k` says. -/
def Child (h : ℕ → ℝ) (y t p : ℕ) : ℕ → Prop
  | 0 => w₁ < wd h y
  | 1 => w₂ < wd h t ∧ wd h y ≤ w₁
  | 2 => hi - lo < wd h p ∧ wd h y ≤ w₁ ∧ wd h t ≤ w₂
  | 3 => τ₁ < EE h y t p ∧ τ₁ < FF h y t p ∧ Open h y t p
  | 4 => τ₂ < EE h y t p ∧ FF h y t p ≤ τ₁ ∧ Open h y t p
  | _ => τ₂ < FF h y t p ∧ EE h y t p ≤ τ₁ ∧ Open h y t p
def Holds (h : ℕ → ℝ) (s : Step) : Prop := Child h s.x s.t s.p s.k

/-- At each angle and sign one of the six children holds. -/
def Stopped (h : ℕ → ℝ) : Prop := ∀ y f, ∃ k < 6, Holds h ⟨y, f, k⟩

/-- No h has all of this and satisfies the rows of all the steps. -/
def Closed (l : List Step) : Prop := ∀ h, Facts h → Stopped h → (∀ s ∈ l, Holds h s) → False

theorem close_turn (x : ℕ) (f : Bool) {l : List Step} (h0 : Closed (⟨x, f, 0⟩ :: l)) (h1 : Closed (⟨x, f, 1⟩ :: l)) (h2 : Closed (⟨x, f, 2⟩ :: l))
    (h3 : Closed (⟨x, f, 3⟩ :: l)) (h4 : Closed (⟨x, f, 4⟩ :: l)) (h5 : Closed (⟨x, f, 5⟩ :: l)) : Closed l := by
  intro h F H hl
  obtain ⟨k, hk, hs⟩ := H x f
  have all : ∀ s ∈ (⟨x, f, k⟩ : Step) :: l, Holds h s := by
    intro s m; rcases List.mem_cons.1 m with e | m
    · rw [e]; exact hs
    · exact hl s m
  match k, hk with
  | 0, _ => exact h0 h F H all
  | 1, _ => exact h1 h F H all
  | 2, _ => exact h2 h F H all
  | 3, _ => exact h3 h F H all
  | 4, _ => exact h4 h F H all
  | 5, _ => exact h5 h F H all

/-- At the start W fails, for both signs. -/
theorem close_start (f : Bool) (l : List Step) : Closed (⟨0, f, 0⟩ :: l) := by
  intro h F _ hl
  have a : w₁ < wd h 0 := hl _ List.mem_cons_self
  have b := F.first
  simp only [wd, zero_add] at a; linarith

/-! ### Sines and right sides, held and true -/

lemma sn_err {k : ℕ} (hk : k ≤ 32) : |sn k * 2 ^ 48 - sine k| ≤ 1 := sine_err hk
lemma cA_err : |sn 544 * 2 ^ 48 - cA| ≤ 1 := sin_of_good (by have := others; simp only [Bool.and_eq_true] at this; exact this.1.1.1.1.1)
lemma cB_err : |sn 224 * 2 ^ 48 - cB| ≤ 1 := sin_of_good (by have := others; simp only [Bool.and_eq_true] at this; exact this.1.1.1.1.2)
lemma cC_err : |sn 320 * 2 ^ 48 - cC| ≤ 1 := sin_of_good (by have := others; simp only [Bool.and_eq_true] at this; exact this.1.1.1.2)

lemma rW_eq : (rW : ℝ) = 2 ^ 88 * w₁ := by unfold rW w₁ W1; norm_num
lemma rH_eq : (rH : ℝ) = 2 ^ 88 * w₂ := by unfold rH w₂ W2; norm_num
lemma rV_eq : (rV : ℝ) = 2 ^ 88 * (hi - lo) := by unfold rV hi lo cHi cLo; norm_num
lemma T1_eq : (T1 : ℝ) = 2 ^ 40 * (cA * hi) := by unfold T1 cA hi cHi; norm_num
lemma T2_eq : (T2 : ℝ) = 2 ^ 40 * (cB * w₁ + cC * w₂ - cA * lo) := by unfold T2 cA cB cC w₁ w₂ lo W1 W2 cLo; norm_num
lemma T1_err : |2 ^ 88 * τ₁ - T1| ≤ 2 ^ 40 := by
  have a := cA_err
  have h0 : 0 ≤ hi := by unfold hi; positivity
  have h1 : hi ≤ 1 := by unfold hi cHi; norm_num
  rw [T1_eq, τ₁, show (2:ℝ) ^ 88 * (sn 544 * hi) - 2 ^ 40 * (cA * hi) = 2 ^ 40 * ((sn 544 * 2 ^ 48 - cA) * hi) by ring, abs_mul, abs_mul, abs_of_nonneg h0, abs_of_pos (by positivity : (0:ℝ) < 2 ^ 40)]
  have := mul_le_mul a h1 h0 zero_le_one
  linarith [mul_le_mul_of_nonneg_left this (by positivity : (0:ℝ) ≤ 2 ^ 40)]
lemma T2_err : |2 ^ 88 * τ₂ - T2| ≤ 2 ^ 40 := by
  have a := cA_err; have b := cB_err; have c := cC_err
  have h1 : 0 ≤ w₁ := by unfold w₁; positivity
  have h2 : 0 ≤ w₂ := by unfold w₂; positivity
  have h3 : 0 ≤ lo := by unfold lo; positivity
  have h4 : w₁ + w₂ + lo ≤ 1 := by unfold w₁ w₂ lo W1 W2 cLo; norm_num
  rw [T2_eq, τ₂, show (2:ℝ) ^ 88 * (sn 224 * w₁ + sn 320 * w₂ - sn 544 * lo) - 2 ^ 40 * (cB * w₁ + cC * w₂ - cA * lo)
    = 2 ^ 40 * ((sn 224 * 2 ^ 48 - cB) * w₁ + (sn 320 * 2 ^ 48 - cC) * w₂ - (sn 544 * 2 ^ 48 - cA) * lo) by ring, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 ^ 40)]
  have : |(sn 224 * 2 ^ 48 - cB) * w₁ + (sn 320 * 2 ^ 48 - cC) * w₂ - (sn 544 * 2 ^ 48 - cA) * lo| ≤ 1 := by
    rw [abs_le] at a b c ⊢
    constructor <;> nlinarith [mul_le_mul_of_nonneg_right a.1 h3, mul_le_mul_of_nonneg_right a.2 h3, mul_le_mul_of_nonneg_right b.1 h1, mul_le_mul_of_nonneg_right b.2 h1, mul_le_mul_of_nonneg_right c.1 h2, mul_le_mul_of_nonneg_right c.2 h2]
  linarith [mul_le_mul_of_nonneg_left this (by positivity : (0:ℝ) ≤ 2 ^ 40)]
lemma τ_le : τ₁ ≤ τ₂ := by
  have a := T1_err; have b := T2_err
  have c : (T1 : ℝ) + 2 ^ 41 ≤ T2 := by unfold T1 T2; norm_num
  rw [abs_le] at a b
  have : (2:ℝ) ^ 88 * τ₁ ≤ 2 ^ 88 * τ₂ := by linarith [a.1, a.2, b.1, b.2]
  exact le_of_mul_le_mul_left this (by positivity)

end TwoCuts
