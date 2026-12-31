module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Topology.EMetricSpace.BoundedVariation

@[expose] public section

/-!
# Convex covers of the closed curves of length 1

A closed-curve form of Leo Moser's worm problem asks for the least area of a convex set in the plane that holds a congruent copy of
every closed curve of length 1. The theorem below says that some such set has area less than 0.107.

The plane is `ℂ`, with its usual distance and with Lebesgue measure as the area.
-/

open MeasureTheory Set

namespace ConvexCover

/-- `γ`, on the interval from 0 to 1, is a closed curve of length 1: it is continuous, it ends where it starts, and its length, which is the
supremum of the lengths of its inscribed polygons, is 1. -/
def IsClosedUnitCurve (γ : ℝ → ℂ) : Prop :=
  ContinuousOn γ (Icc 0 1) ∧ γ 0 = γ 1 ∧ eVariationOn γ (Icc 0 1) = 1

/-- `S` is a convex cover: it is convex, and every closed curve of length 1 can be moved into it by an isometry of the plane.
Reflections are allowed. -/
def IsConvexCover (S : Set ℂ) : Prop :=
  Convex ℝ S ∧ ∀ γ, IsClosedUnitCurve γ → ∃ g : ℂ ≃ᵢ ℂ, g '' (γ '' Icc 0 1) ⊆ S

/-- Some convex set that holds a congruent copy of every closed curve of length 1 has area less than 0.107. -/
theorem exists_area_lt_five_circuits : ∃ S : Set ℂ, IsConvexCover S ∧ volume S < ENNReal.ofReal 0.107 := by
  sorry

end ConvexCover
