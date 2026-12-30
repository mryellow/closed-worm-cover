module

public import TwoCuts

@[expose] public section

/-! The proof of the theorem in `ChallengeTwoCuts.lean`. Its definitions are those of `ConvexCover/Defs.lean`. -/

open MeasureTheory Set

namespace ConvexCover

/-- Some convex set that holds a congruent copy of every closed curve of length 1 has area less than 0.1075. -/
theorem exists_area_lt_two_cuts : ∃ S : Set ℂ, IsConvexCover S ∧ volume S < ENNReal.ofReal 0.1075 :=
  ⟨TwoCuts.hex, TwoCuts.cover_of_closed TwoCuts.root_closed, TwoCuts.volume_hex⟩

end ConvexCover
