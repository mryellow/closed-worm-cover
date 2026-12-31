# Memory

Numbered gaps. Numbers are never reused; a closed item stays, marked closed, with what closed it.

1. **Closed** 2026-12-29: rounding is covered by `checker/`, which works in whole numbers and accepts the certificate for 0.1023
   (`docs/0004_RESULT.md`).
2. **Open.** The argument for the bound is written in `docs/0001_BOUND_ARGUMENT.md` (Canonical). It has been through the
   review loop, and its expansion is tested by `verification/formulas.py`. No mathematician has read it.
3. **Open.** The shapes come from short random searches. `spikes/0002-better-shapes` found better ones, whose least area is 0.1024.
   Its tuner overrates sets, because its inner search misses placements: confirm any new set with the walk. More bodies or curves
   with no mirror line have not been tried.
4. **Closed** 2026-12-29: the 2020 paper was read in full from its ar5iv text, except the end of its reference list. What is used from
   it is in the provenance of `docs/0001_BOUND_ARGUMENT.md`.
5. **Open.** Novelty rests on searches of the web, arXiv, Semantic Scholar and OpenAlex on 2026-12-29. A paper of December 2026
   (arXiv:2612.07404) still gives 0.1 as the bound and credits the 2020 paper. Ask the 2020 authors
   before claiming a record.
   For the upper bound the web, arXiv and OpenAlex were searched on 2026-12-31. None has a published cover smaller than the 0.11023 of 2018, which the same paper credits. Its author has not been asked either.
6. **Closed** 2026-12-29: the review loop of the other projects is set up in `WORKFLOW.md`, by the owner's direction.
7. **Closed** 2026-12-29: `docs/0003_CHECKER_PROMPT.md` has the layout of the files and is Canonical.
8. **Open.** The certificate for 0.1023 is 868 MB, in `certificates/` on this machine only, which git ignores. It can be written again in 16 minutes. If
   the result is published it needs a place of its own.
9. **Open.** The Lean proof (`docs/0006_LEAN_RESULT.md`) stops at 0.1004. The authors of the 2020 paper give numerical evidence that its three
   curves cannot go significantly beyond 0.10044. More needs a second rectangle or a square. With one square, 0.1010 took forty times the boxes in the older search.
10. **Open.** Nothing has been submitted to the Palomar registry. Its own workflow passed on GitHub for commit
   `a984c93` (`docs/0006_LEAN_RESULT.md`). Still to do: read that run's report for warnings, and the owner confirms how they stand to the work. The author's name in `lean/formalization.yaml` is the one of the owner's earlier project.
   After `a984c93` the check would have failed: 16 Lean files of spikes 0008 and 0009 had no `module` header, which the registry asks of every `.lean` file in the repo. They have it since 2026-12-31, and the workflow now runs on a change to any `.lean` file.
   **This repo and the sister repo are private for now, by the owner's decision of 2026-12-31. They submit later.** The registry takes only a public repo, and the workflow fetches it without signing in, so the workflow skips itself while the repo is private. Once it is public, start it by hand and wait for both runs to pass before submitting.
   The run for 0.1075 may be too long for the registry's second kernel, `con-ron`: it took 2 hours on a busy laptop (`docs/0011` §4). If the run ends with `palomar.second_kernel_inconclusive`, ask for a machine with more time, or make the certificate cheaper to check.
11. **Open.** `docs/0007_CORNER_CUT_AT_45.md` is a Draft. It has not been through the review loop, and no mathematician has read it.
12. **Open.** The two covers of `spikes/0005-cover-loop` (0.107752, and 0.109077 with no flips) rest on its `ARGUMENT.md`, which has not been through the review loop and which no mathematician has read.
   Their trees are in its `certificates/`, on this machine only. The second checker has tested only 1 leaf in 200 of the tree for 0.109077: `./queue.sh 2 2` goes on with the rest.
   The same pentagon at the goal 0.985 is proved in Lean to be a cover of area less than 0.10996 (`docs/0009_LEAN_COVER_RESULT.md`), which does not rest on `ARGUMENT.md`.
13. **Open.** The Lean proof of the small cover stops at 0.10996. By the kernel's time for a leaf (about 25 ms), 0.108186 with 943,441 leaves would take about 7 hours of processor time and 0.107752 about 19, and the sources about 180 and 530 MB, which is too much for git as they are.
   The hexagon of item 15 is smaller than both and is proved, so nothing is gained by going on.
14. **Closed** 2026-12-31: `lean/formalization.yaml` covers the lower bound and the cover of area less than 0.1075, and the registry's workflow runs once for each. One comparator configuration is one submission, so they are two submissions with the same metadata.
   The cover of area less than 0.10996 is named there as a weaker result and has no run of its own. The registry's own code accepts the metadata. The workflow has not run on GitHub since (item 10).
15. **Closed** 2026-12-31: a cover of area less than 0.1075 is proved in Lean (`docs/0011_LEAN_TWO_CUTS_RESULT.md`), from the 6,750 leaves of `TWO.md` in the sister repo `closed-worm-criterion`.
16. **Open.** The smallest cover known here, 0.1065942, is in the sister repo (`STRIP.md`, commit `1d8a6e1`). It replaces 0.106901 (`SECOND_DIP.md`). Its checker uses floating point with a margin of 1e-6, and no mathematician has read it.
   It is one proof for any convex polygon with two parallel sides, with few steps by hand, but it has 231,476 leaves and 1,835,596 cells. `spikes/0010-lean-strip` found that its idea of following a dip does not help in Lean.
   **What does work there:** the proof of `docs/0010` with cuts that are not parallel. By it a cover of area less than 0.107 is proved in Lean since 2026-12-31 (`docs/0013_LEAN_FIVE_CIRCUITS_RESULT.md`), from 23,858 leaves. A smaller area was not tried. The number of leaves depends on the program's choices by a fifth or more.
   Its tree is in the spike's `certificates/107.xz`, on this machine only. The numbers of the leaves are in `lean/FiveCircuits/Certificate/`, so the tree is needed only to write those files again.
   The tree for 0.107046 of the same repo is not needed any more.
17. **Open.** The cover of area less than 0.107 is not in `lean/formalization.yaml` and has no run in the registry's workflow. Both still have the one of 0.1075. The registry's second kernel, `con-ron`, was not run on it, and by its time for 0.1075 it would need about 7 hours, more than the registry gives. Whether to submit it in place of 0.1075, beside it, or not at all is the owner's choice.
