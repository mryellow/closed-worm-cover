module

public import SmallCover

@[expose] public section

/-! The proof of the theorem in `ChallengeCover.lean`. Its definitions are those of `ConvexCover/Defs.lean`. -/

open MeasureTheory Set

namespace ConvexCover

/-- Some convex set that holds a congruent copy of every closed curve of length 1 has area less than 0.10996. -/
theorem exists_area_lt : ∃ S : Set ℂ, IsConvexCover S ∧ volume S < ENNReal.ofReal 0.10996 :=
  ⟨SmallCover.pent, SmallCover.cover_of_good SmallCover.root_good, SmallCover.volume_pent⟩

end ConvexCover
