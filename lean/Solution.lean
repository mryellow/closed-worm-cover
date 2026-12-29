module

public import ConvexCover

@[expose] public section

/-! The proof of the theorem in `Challenge.lean`. Its definitions are those of `ConvexCover/Defs.lean`. -/

open MeasureTheory Set

namespace ConvexCover

/-- Every convex set that holds a congruent copy of every closed curve of length 1 has area more than 0.1004. -/
theorem area_gt (S : Set ℂ) (hS : IsConvexCover S) : ENNReal.ofReal 0.1004 < volume S :=
  area_gt_of_root root_covered S hS

end ConvexCover
