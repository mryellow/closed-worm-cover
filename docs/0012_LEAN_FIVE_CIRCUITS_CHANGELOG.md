# Changelog: 0012 A proof in Lean that a convex cover of area less than 0.107 exists

- **Before review, 2026-12-31.** Written after spike 0010. U-G1: AC-1 made the check work out which children are ruled out, in place of a list in the certificate. AC-5 put the mirror image and the half turn at the four ends into the argument (§6), where the spike had them only in its programs. Lemma 1 and both symmetries were compared
  with a direct test on 81,000 random polygons, and leaving out any one relation was found false.
- **Round 1** (`20261231-004`): 0/1/0. A closed path is defined by the children that hold at its steps, not by their rows: at equality the rows of a ruled-out child do not contradict the path.
- **Round 2** (`20261231-005`): 0/0/0.
- **Round 3** (`20261231-006`): 0/0/0, confirming, with the kernel's result on all leaves added to §12. Canonical. No rule cost more than it caught.
- Implemented by `lean/`. The code review is `20261231-007`: 0/0/0. The closure is `docs/0013`.
