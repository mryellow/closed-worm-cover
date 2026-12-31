module

public import FiveCircuits

@[expose] public section

/-! The proof of the theorem in `ChallengeFiveCircuits.lean`. Its definitions are those of `ConvexCover/Defs.lean`. -/

open MeasureTheory Set

namespace ConvexCover

/-- Some convex set that holds a congruent copy of every closed curve of length 1 has area less than 0.107. -/
theorem exists_area_lt_five_circuits : ∃ S : Set ℂ, IsConvexCover S ∧ volume S < ENNReal.ofReal 0.107 :=
  ⟨FiveCircuits.hex, FiveCircuits.cover_of_closed FiveCircuits.root_closed, FiveCircuits.volume_hex⟩

end ConvexCover
