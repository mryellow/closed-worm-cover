module

public import TwoCuts.Check
public import TwoCuts.Turn

@[expose] public section

/-! Many numbers in one: what the sums of the check say about sums of coefficients times h (`docs/0010` §10). -/

open Finset
namespace TwoCuts

abbrev BB : ℕ := 2 ^ 96
/-- The numbers `f y`, 96 bits each. -/
def pk (L : ℕ) (f : ℕ → ℕ) : ℕ := ∑ y ∈ range L, f y * BB ^ y
/-- `N` holds coefficients of `h` that give the value `v`, and they add to at most `b`. -/
def Rep (h : ℕ → ℝ) (N : ℕ) (v : ℝ) (b : ℕ) : Prop :=
  ∃ f : ℕ → ℕ, N = pk 4608 f ∧ v = ∑ y ∈ range 4608, (f y : ℝ) * h y ∧ ∑ y ∈ range 4608, f y ≤ b

variable {h : ℕ → ℝ}

lemma rep_zero : Rep h 0 0 0 := ⟨fun _ ↦ 0, by simp [pk], by simp, by simp⟩
lemma Rep.add {N M : ℕ} {v w : ℝ} {b c : ℕ} (hN : Rep h N v b) (hM : Rep h M w c) : Rep h (N + M) (v + w) (b + c) := by
  obtain ⟨f, e1, e2, hf⟩ := hN; obtain ⟨g, e3, e4, hg⟩ := hM
  rw [e1, e2, e3, e4]
  refine ⟨fun y ↦ f y + g y, ?_, ?_, ?_⟩
  · simp only [pk, add_mul, Finset.sum_add_distrib]
  · push_cast; simp only [add_mul, Finset.sum_add_distrib]
  · rw [Finset.sum_add_distrib]; omega
lemma Rep.mul {N : ℕ} {v : ℝ} {b : ℕ} (w : ℕ) (hN : Rep h N v b) : Rep h (w * N) (w * v) (w * b) := by
  obtain ⟨f, e1, e2, hf⟩ := hN
  rw [e1, e2]
  refine ⟨fun y ↦ w * f y, ?_, ?_, ?_⟩
  · simp only [pk, mul_assoc, Finset.mul_sum]
  · push_cast; simp only [mul_assoc, Finset.mul_sum]
  · rw [← Finset.mul_sum]; exact Nat.mul_le_mul_left _ hf
lemma Rep.mono {N : ℕ} {v : ℝ} {b c : ℕ} (hN : Rep h N v b) (hb : b ≤ c) : Rep h N v c := by
  obtain ⟨f, e, e', hf⟩ := hN; exact ⟨f, e, e', hf.trans hb⟩
lemma rep_pow (c : ℕ) {z : ℕ} (hz : z < 4608) : Rep h (c * BB ^ z) (c * h z) c := by
  refine ⟨fun y ↦ if y = z then c else 0, ?_, ?_, ?_⟩
  · simp only [pk, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_range, hz, ite_true]
  · simp only [Nat.cast_ite, Nat.cast_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_range, hz, ite_true]
  · simp only [Finset.sum_ite_eq', Finset.mem_range, hz, ite_true]; exact le_rfl
lemma rep_sum {N : ℕ → ℕ} {v : ℕ → ℝ} {b : ℕ → ℕ} (n : ℕ) (H : ∀ j < n, Rep h (N j) (v j) (b j)) : Rep h (∑ j ∈ range n, N j) (∑ j ∈ range n, v j) (∑ j ∈ range n, b j) := by
  induction n with
  | zero => simpa using rep_zero
  | succ n ih => simp only [Finset.sum_range_succ]; exact (ih fun j hj ↦ H j (by omega)).add (H n (by omega))

lemma per_mod (per : ∀ y, h (y + 2304) = h y) (y : ℕ) : h (y % 2304) = h y := by
  have : ∀ k z, h (z + 2304 * k) = h z := by
    intro k; induction k with
    | zero => simp
    | succ k ih => intro z; rw [show z + 2304 * (k + 1) = z + 2304 * k + 2304 by ring, per, ih]
  conv_rhs => rw [← Nat.mod_add_div y 2304]
  rw [this]
lemma rep_term (per : ∀ y, h (y + 2304) = h y) (c y : ℕ) : Rep h (term c y) (c * h y) c := by
  have e : term c y = c * BB ^ (y % 2304) := by
    change c <<< (96 * (y % 2304)) = _; rw [Nat.shiftLeft_eq, pow_mul]
  rw [e, ← per_mod per y]; exact rep_pow c ((Nat.mod_lt _ (by norm_num)).trans (by norm_num))

/-! ### Digits -/

lemma pk_lt (L : ℕ) (d : ℕ → ℕ) (hd : ∀ y < L, d y < BB) : pk L d < BB ^ L := by
  induction L with
  | zero => simp [pk]
  | succ L ih =>
    have h1 := ih fun y hy ↦ hd y (by omega)
    have h2 : d L + 1 ≤ BB := hd L (by omega)
    have h3 := Nat.mul_le_mul_right (BB ^ L) h2
    rw [pk, Finset.sum_range_succ, ← pk, pow_succ, mul_comm (BB ^ L)]
    rw [add_mul, one_mul] at h3; omega
lemma pk_add (L M : ℕ) (d : ℕ → ℕ) : pk (L + M) d = pk L d + BB ^ L * pk M (fun y ↦ d (L + y)) := by
  simp only [pk]; rw [Finset.sum_range_add, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun y _ ↦ by rw [pow_add]; ring
lemma pk_digit (L : ℕ) (d : ℕ → ℕ) (hd : ∀ y < L, d y < BB) {k : ℕ} (hk : k < L) : pk L d / BB ^ k % BB = d k := by
  obtain ⟨r, rfl⟩ : ∃ r, L = k + (1 + r) := ⟨L - k - 1, by omega⟩
  have p : 0 < BB ^ k := by positivity
  rw [pk_add, Nat.add_mul_div_left _ _ p, Nat.div_eq_of_lt (pk_lt k d fun y hy ↦ hd y (by omega)), zero_add, pk_add]
  have : pk 1 (fun y ↦ d (k + y)) = d k := by simp [pk]
  rw [this, pow_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hd k hk)]

lemma pow_split {n m k : ℕ} (e : n = m * k) : (2:ℕ) ^ n = (2 ^ m) ^ k := by rw [e, pow_mul]
lemma full_eq : full = BB ^ 2304 := (Nat.pow_eq).trans (pow_split (by norm_num))
attribute [local irreducible] full
lemma fold_raw (p F k : ℕ) : Nat.add (Nat.mod p F) (Nat.shiftRight p k) = p % F + p / 2 ^ k := by rw [← Nat.shiftRight_eq_div_pow]; rfl
lemma ones_raw (A F Y : ℕ) : Nat.mul A (Nat.div (Nat.sub F 1) (Nat.sub Y 1)) = A * ((F - 1) / (Y - 1)) := rfl
lemma below_raw (p n U T : ℕ) : Nat.beq (Nat.land (Nat.sub (Nat.add n (Nat.add U T)) p) T) T = Nat.beq ((n + (U + T) - p) &&& T) T := rfl
lemma fold_spec (per : ∀ y, h (y + 2304) = h y) {p b : ℕ} {v : ℝ} (hp : Rep h p v b) (hb : b < BB) :
    ∃ a : ℕ → ℕ, fold p = pk 2304 a ∧ v = ∑ y ∈ range 2304, (a y : ℝ) * h y ∧ ∀ y < 2304, a y ≤ b := by
  obtain ⟨f, e1, e2, hf⟩ := hp
  rw [e1, e2]
  have le1 : ∀ y < 4608, f y ≤ b := fun y hy ↦ (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.2 hy)).trans hf
  refine ⟨fun y ↦ f y + f (2304 + y), ?_, ?_, ?_⟩
  · have l := pk_lt 2304 f fun y hy ↦ (le1 y (by omega)).trans_lt hb
    have e : pk 4608 f = pk 2304 f + BB ^ 2304 * pk 2304 (fun y ↦ f (2304 + y)) := pk_add 2304 2304 f
    have p : 0 < BB ^ 2304 := by positivity
    rw [fold, fold_raw, pow_split (show 221184 = 96 * 2304 by norm_num), full_eq, e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt l, Nat.add_mul_div_left _ _ p, Nat.div_eq_of_lt l, zero_add]
    simp only [pk, add_mul, Finset.sum_add_distrib]
  · rw [show 4608 = 2304 + 2304 by norm_num, Finset.sum_range_add, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ ↦ by rw [add_comm 2304 y, per]; push_cast; ring
  · intro y hy
    have : ∑ z ∈ ({y, 2304 + y} : Finset ℕ), f z ≤ ∑ z ∈ range 4608, f z :=
      Finset.sum_le_sum_of_subset (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rw [Finset.mem_range]; omega)
    rw [Finset.sum_pair (by omega)] at this; exact this.trans hf

lemma ones_gen (A X n : ℕ) (hX : 2 ≤ X) : A * ((X ^ n - 1) / (X - 1)) = ∑ i ∈ range n, A * X ^ i := by rw [← Nat.geomSum_eq hX, Finset.mul_sum]
lemma pk_const (A L : ℕ) : ∑ i ∈ range L, A * BB ^ i = pk L (fun _ ↦ A) := rfl
lemma pk_every (A n : ℕ) : ∑ k ∈ range n, A * (BB ^ 16) ^ k = pk (n * 16) (fun y ↦ if y % 16 = 0 then A else 0) := by
  induction n with
  | zero => simp [pk]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.succ_mul, pk_add]; refine congrArg (pk (n * 16) _ + ·) ?_
    rw [pk, Finset.sum_eq_single 0]
    · have : (BB ^ 16) ^ n = BB ^ (n * 16) := by rw [Nat.mul_comm n 16]; exact (Nat.pow_mul BB 16 n).symm
      rw [this, pow_zero, mul_one, ite_eq_left (by omega)]; exact Nat.mul_comm _ _
    · intro j hj h0; rw [ite_eq_right, zero_mul]; have := Finset.mem_range.1 hj; omega
    · intro h; exact absurd (Finset.mem_range.2 (by norm_num)) h
lemma tops_gen (L F : ℕ) (hF : F = BB ^ L) : Nat.mul (Nat.pow 2 95) (Nat.div (Nat.sub F 1) (Nat.sub (Nat.pow 2 96) 1)) = pk L (fun _ ↦ 2 ^ 95) := by
  rw [ones_raw, hF]; exact (ones_gen (2 ^ 95) BB L (by norm_num)).trans (pk_const _ _)
lemma places_gen (n F Y A : ℕ) (hY : Y = BB ^ 16) (hF : F = Y ^ n) : Nat.mul A (Nat.div (Nat.sub F 1) (Nat.sub Y 1)) = pk (n * 16) (fun y ↦ if y % 16 = 0 then A else 0) := by
  have h2 : 2 ≤ BB ^ 16 := Nat.one_lt_pow (by norm_num) (by norm_num)
  rw [ones_raw, hF, hY]; exact (ones_gen A (BB ^ 16) n h2).trans (pk_every _ _)
lemma pow_two_step {F Y : ℕ} (L n : ℕ) (hF : F = BB ^ L) (hY : Y = BB ^ 16) (e : L = 16 * n) : F = Y ^ n := by rw [hF, hY, e, Nat.pow_mul]
lemma below_spec {a c : ℕ → ℕ} (ha : ∀ y < 2304, a y < 2 ^ 95) (hc : ∀ y < 2304, c y < 3 * 2 ^ 93) (H : below (pk 2304 a) (pk 2304 c) = true) {y : ℕ} (hy : y < 2304) :
    a y ≤ c y + if y % 16 = 0 then bigP else 0 := by
  let d : ℕ → ℕ := fun y ↦ c y + (if y % 16 = 0 then bigP else 0) + 2 ^ 95 - a y
  have tops_eq : tops = pk 2304 (fun _ ↦ 2 ^ 95) := tops_gen 2304 full full_eq
  have places_eq : places = pk 2304 (fun y ↦ if y % 16 = 0 then bigP else 0) :=
    places_gen 144 full (Nat.pow 2 1536) bigP ((Nat.pow_eq).trans (pow_split (by norm_num))) (pow_two_step 2304 144 full_eq ((Nat.pow_eq).trans (pow_split (by norm_num))) (by norm_num))
  have P1 : bigP < 2 ^ 93 := by unfold bigP; norm_num
  have dl : ∀ y < 2304, d y < BB := by
    intro y hy; have := hc y hy; simp only [d]; split <;> simp only [BB] <;> omega
  have e : pk 2304 c + (places + tops) - pk 2304 a = pk 2304 d := by
    have : pk 2304 c + (places + tops) = pk 2304 d + pk 2304 a := by
      rw [places_eq, tops_eq]; simp only [pk, ← Finset.sum_add_distrib, ← add_mul]
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      have := ha y (Finset.mem_range.1 hy)
      congr 1; simp only [d]; omega
    omega
  have H' : (pk 2304 d &&& tops) = tops := by rw [below, below_raw] at H; rw [← e]; exact Nat.eq_of_beq_eq_true H
  have bit : ∀ f : ℕ → ℕ, (∀ y < 2304, f y < BB) → (pk 2304 f).testBit (96 * y + 95) = (f y).testBit 95 := by
    intro f hf
    have := pk_digit 2304 f hf hy
    rw [← this, Nat.testBit_mod_two_pow, ← pow_mul, Nat.testBit_div_two_pow]; simp [Nat.add_comm]
  have t : (pk 2304 d &&& tops).testBit (96 * y + 95) = true := by
    rw [H', tops_eq, bit _ (fun _ _ ↦ by norm_num)]; exact Nat.testBit_two_pow_self
  rw [Nat.testBit_and, Bool.and_eq_true, bit d dl] at t
  have : 2 ^ 95 ≤ d y := by
    by_contra! l; rw [Nat.testBit_lt_two_pow l] at t; exact absurd t.1 (by simp)
  have := ha y hy; simp only [d] at *; omega

/-! ### The weights at the places -/

lemma spread_spec (b n : ℕ) : ∀ w e t, ∃ g : ℕ → ℕ, spread b n w e t = (e * (BB ^ 16) ^ n + ∑ j ∈ range n, g j * (BB ^ 16) ^ j, t + ∑ j ∈ range n, g j) := by
  induction n with
  | zero => intro w e t; exact ⟨fun _ ↦ 0, by simp [spread]⟩
  | succ n ih =>
    intro w e t
    obtain ⟨g, hg⟩ := ih (w >>> b) (e <<< 1536 + w % 2 ^ b) (t + w % 2 ^ b)
    refine ⟨fun j ↦ if j < n then g j else w % 2 ^ b, ?_⟩
    have s1 : ∑ j ∈ range n, (if j < n then g j else w % 2 ^ b) = ∑ j ∈ range n, g j := Finset.sum_congr rfl fun j hj ↦ ite_eq_left (Finset.mem_range.1 hj)
    have s2 : ∑ j ∈ range n, (if j < n then g j else w % 2 ^ b) * (BB ^ 16) ^ j = ∑ j ∈ range n, g j * (BB ^ 16) ^ j := Finset.sum_congr rfl fun j hj ↦ by rw [ite_eq_left (Finset.mem_range.1 hj)]
    have X : (2:ℕ) ^ 1536 = BB ^ 16 := pow_split (by norm_num)
    refine Eq.trans (show spread b (n + 1) w e t = spread b n (w >>> b) (e <<< 1536 + w % 2 ^ b) (t + w % 2 ^ b) from rfl) (hg.trans ?_)
    rw [Nat.shiftLeft_eq, X]
    generalize BB ^ 16 = Y at *
    rw [Finset.sum_range_succ, Finset.sum_range_succ, s1, s2]
    simp only [lt_irrefl, ite_false]
    refine Prod.ext ?_ ?_
    · simp only; ring
    · simp only; ring

end TwoCuts
