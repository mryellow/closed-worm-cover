module

public import ConvexCover.Area
public import ConvexCover.Check

@[expose] public section

/-! What the check of a box proves. Everything here is in units of 2^-20. -/

open MeasureTheory Set

namespace ConvexCover

/-- The five numbers: the segment's `x`, `y`, the rectangle's `x`, `y`, and `u`. -/
abbrev Z := Fin 5 → ℝ

lemma i_mul (a b : Int) : Int.mul a b = a * b := rfl
lemma i_add (a b : Int) : Int.add a b = a + b := rfl
lemma i_sub (a b : Int) : Int.sub a b = a - b := rfl

noncomputable def F.eval (f : F) (z : Z) : ℝ :=
  (1099511627776 + z 4 ^ 2) * (f.a0 + f.a1 * z 0 + f.a2 * z 1 + f.a3 * z 2 + f.a4 * z 3 + f.a5 * (z 0 * z 3 - z 1 * z 2))
  + (1099511627776 - z 4 ^ 2) * (f.b0 + f.b1 * z 0 + f.b2 * z 1 + f.b3 * z 2 + f.b4 * z 3)
  + 2097152 * z 4 * (f.g0 + f.g1 * z 0 + f.g2 * z 1 + f.g3 * z 2 + f.g4 * z 3)

lemma eval_add (f g : F) (z : Z) : (f.add g).eval z = f.eval z + g.eval z := by
  simp only [F.add, F.eval, i_add]; push_cast; ring

lemma eval_smul (k : Int) (f : F) (z : Z) : (f.smul k).eval z = k * f.eval z := by
  simp only [F.smul, F.eval, i_mul]; push_cast; ring

lemma eval_zero (z : Z) : zero.eval z = 0 := by simp [zero, F.eval]

/-- `z` is in the box. -/
structure Bx.Mem (b : Bx) (z : Z) : Prop where
  m0 : |z 0 - b.c1| ≤ b.h1
  m1 : |z 1 - b.c2| ≤ b.h2
  m2 : |z 2 - b.c3| ≤ b.h3
  m3 : |z 3 - b.c4| ≤ b.h4
  m4 : |z 4 - b.u| ≤ b.w

lemma cast_ab (x : Int) : ((ab x : Int) : ℝ) = |(x : ℝ)| := by simp [ab]

lemma abs_mul_le {c d h : ℝ} (hd : |d| ≤ h) : |c * d| ≤ |c| * h := by
  rw [abs_mul]; exact mul_le_mul_of_nonneg_left hd (abs_nonneg _)

/-- The size of a form in the shifts. -/
lemma form_le {x1 x2 x3 x4 x5 d1 d2 d3 d4 h1 h2 h3 h4 : ℝ} (m1 : |d1| ≤ h1) (m2 : |d2| ≤ h2) (m3 : |d3| ≤ h3) (m4 : |d4| ≤ h4) :
    |x1 * d1 + x2 * d2 + x3 * d3 + x4 * d4 + x5 * (d1 * d4 - d2 * d3)| ≤
      |x1| * h1 + |x2| * h2 + |x3| * h3 + |x4| * h4 + |x5| * (h1 * h4 + h2 * h3) := by
  have hX : |d1 * d4 - d2 * d3| ≤ h1 * h4 + h2 * h3 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    have := abs_nonneg d1; have := abs_nonneg d2; have := abs_nonneg d3; have := abs_nonneg d4
    gcongr <;> linarith
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)) ?_)) ?_) <;> exact abs_mul_le ‹_›

lemma lower_le (f : F) {b : Bx} {z : Z} (hz : b.Mem z) : (f.lower b : ℝ) ≤ f.eval z := by
  obtain ⟨m0, m1, m2, m3, m4⟩ := hz
  simp only [F.lower, i_mul, i_add, i_sub, N2]
  push_cast [cast_ab]
  set d1 := z 0 - b.c1 with e1; set d2 := z 1 - b.c2 with e2; set d3 := z 2 - b.c3 with e3
  set d4 := z 3 - b.c4 with e4; set d := z 4 - b.u with e5
  have z0 : z 0 = b.c1 + d1 := by rw [e1]; ring
  have z1 : z 1 = b.c2 + d2 := by rw [e2]; ring
  have z2 : z 2 = b.c3 + d3 := by rw [e3]; ring
  have z3 : z 3 = b.c4 + d4 := by rw [e4]; ring
  have z4 : z 4 = b.u + d := by rw [e5]; ring
  simp only [F.eval, z0, z1, z2, z3, z4]
  clear_value d1 d2 d3 d4 d
  clear z0 z1 z2 z3 z4 e1 e2 e3 e4 e5
  generalize (b.c1 : ℝ) = c1 at *; generalize (b.c2 : ℝ) = c2 at *; generalize (b.c3 : ℝ) = c3 at *
  generalize (b.c4 : ℝ) = c4 at *; generalize (b.u : ℝ) = u at *; generalize (b.w : ℝ) = w at *
  generalize (b.h1 : ℝ) = h1 at *; generalize (b.h2 : ℝ) = h2 at *; generalize (b.h3 : ℝ) = h3 at *
  generalize (b.h4 : ℝ) = h4 at *
  generalize ea0 : (f.a0 : ℝ) + f.a1 * c1 + f.a2 * c2 + f.a3 * c3 + f.a4 * c4 + f.a5 * (c1 * c4 - c2 * c3) = a0
  generalize ea1 : (f.a1 : ℝ) + f.a5 * c4 = a1
  generalize ea2 : (f.a2 : ℝ) - f.a5 * c3 = a2
  generalize ea3 : (f.a3 : ℝ) - f.a5 * c2 = a3
  generalize ea4 : (f.a4 : ℝ) + f.a5 * c1 = a4
  generalize eb0 : (f.b0 : ℝ) + f.b1 * c1 + f.b2 * c2 + f.b3 * c3 + f.b4 * c4 = b0
  generalize eg0 : (f.g0 : ℝ) + f.g1 * c1 + f.g2 * c2 + f.g3 * c3 + f.g4 * c4 = g0
  have k1 := neg_le_of_abs_le (form_le (x1 := (1099511627776 + u * u) * a1 + (1099511627776 - u * u) * f.b1 + 2097152 * u * f.g1)
    (x2 := (1099511627776 + u * u) * a2 + (1099511627776 - u * u) * f.b2 + 2097152 * u * f.g2)
    (x3 := (1099511627776 + u * u) * a3 + (1099511627776 - u * u) * f.b3 + 2097152 * u * f.g3)
    (x4 := (1099511627776 + u * u) * a4 + (1099511627776 - u * u) * f.b4 + 2097152 * u * f.g4)
    (x5 := (1099511627776 + u * u) * f.a5) m0 m1 m2 m3)
  have k2 := form_le (x1 := 2 * u * (a1 - f.b1) + 2097152 * f.g1) (x2 := 2 * u * (a2 - f.b2) + 2097152 * f.g2)
    (x3 := 2 * u * (a3 - f.b3) + 2097152 * f.g3) (x4 := 2 * u * (a4 - f.b4) + 2097152 * f.g4) (x5 := 2 * u * f.a5) m0 m1 m2 m3
  have k3 := neg_le_of_abs_le (form_le (x1 := a1 - f.b1) (x2 := a2 - f.b2) (x3 := a3 - f.b3) (x4 := a4 - f.b4) (x5 := (f.a5 : ℝ)) m0 m1 m2 m3)
  have w0 : 0 ≤ w := (abs_nonneg _).trans m4
  -- the terms with one factor of the change of `u`
  have l2 : -(w * (|2 * u * (a0 - b0) + 2097152 * g0| + (|2 * u * (a1 - f.b1) + 2097152 * f.g1| * h1
      + |2 * u * (a2 - f.b2) + 2097152 * f.g2| * h2 + |2 * u * (a3 - f.b3) + 2097152 * f.g3| * h3
      + |2 * u * (a4 - f.b4) + 2097152 * f.g4| * h4 + |2 * u * f.a5| * (h1 * h4 + h2 * h3)))) ≤
      d * ((2 * u * (a0 - b0) + 2097152 * g0) + ((2 * u * (a1 - f.b1) + 2097152 * f.g1) * d1
      + (2 * u * (a2 - f.b2) + 2097152 * f.g2) * d2 + (2 * u * (a3 - f.b3) + 2097152 * f.g3) * d3
      + (2 * u * (a4 - f.b4) + 2097152 * f.g4) * d4 + 2 * u * f.a5 * (d1 * d4 - d2 * d3))) := by
    refine neg_le_of_abs_le ?_
    rw [abs_mul]
    exact mul_le_mul m4 ((abs_add_le _ _).trans (by gcongr)) (abs_nonneg _) w0
  -- the terms with its square
  have l3 : w * w * min 0 (a0 - b0 - (|a1 - f.b1| * h1 + |a2 - f.b2| * h2 + |a3 - f.b3| * h3 + |a4 - f.b4| * h4
      + |(f.a5 : ℝ)| * (h1 * h4 + h2 * h3))) ≤ d * d * (a0 - b0 + ((a1 - f.b1) * d1 + (a2 - f.b2) * d2 + (a3 - f.b3) * d3
      + (a4 - f.b4) * d4 + f.a5 * (d1 * d4 - d2 * d3))) := by
    set Y := a0 - b0 - (|a1 - f.b1| * h1 + |a2 - f.b2| * h2 + |a3 - f.b3| * h3 + |a4 - f.b4| * h4 + |(f.a5 : ℝ)| * (h1 * h4 + h2 * h3))
    have y1 : min 0 Y ≤ 0 := min_le_left _ _
    have y2 : min 0 Y ≤ a0 - b0 + ((a1 - f.b1) * d1 + (a2 - f.b2) * d2 + (a3 - f.b3) * d3
      + (a4 - f.b4) * d4 + f.a5 * (d1 * d4 - d2 * d3)) := (min_le_right _ _).trans (by simp only [Y]; linarith)
    have y3 : d * d ≤ w * w := by rw [← abs_mul_abs_self d]; exact mul_self_le_mul_self (abs_nonneg _) m4
    calc w * w * min 0 Y ≤ d * d * min 0 Y := mul_le_mul_of_nonpos_right y3 y1
      _ ≤ _ := mul_le_mul_of_nonneg_left y2 (mul_self_nonneg _)
  subst ea0 ea1 ea2 ea3 ea4 eb0 eg0
  linear_combination k1 + l2 + l3

lemma plain_le (f : F) {b : Bx} {z : Z} (hz : b.Mem z) : (f.plain b : ℝ) ≤ f.a0 + f.a1 * z 0 + f.a2 * z 1 := by
  simp only [F.plain, i_mul, i_add, i_sub]; push_cast [cast_ab]
  have := neg_le_of_abs_le (abs_mul_le (c := (f.a1 : ℝ)) hz.m0); have := neg_le_of_abs_le (abs_mul_le (c := (f.a2 : ℝ)) hz.m1)
  linarith

end ConvexCover
