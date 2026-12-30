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
6. **Closed** 2026-12-29: the review loop of the other projects is set up in `WORKFLOW.md`, by the owner's direction.
7. **Closed** 2026-12-29: `docs/0003_CHECKER_PROMPT.md` has the layout of the files and is Canonical.
8. **Open.** The certificate for 0.1023 is 868 MB, in `certificates/` on this machine only, which git ignores. It can be written again in 16 minutes. If
   the result is published it needs a place of its own.
9. **Open.** The Lean proof (`docs/0006_LEAN_RESULT.md`) stops at 0.1004. The authors of the 2020 paper give numerical evidence that its three
   curves cannot go significantly beyond 0.10044. More needs a second rectangle or a square. With one square, 0.1010 took forty times the boxes in the older search.
10. **Open.** Nothing has been submitted to the Palomar registry. Its own workflow passed on GitHub for commit
   `a984c93` (`docs/0006_LEAN_RESULT.md`). Still to do: read that run's report for warnings, and the owner confirms how they stand to the work. The author's name in `lean/formalization.yaml` is the one of the owner's earlier project.
11. **Open.** `docs/0007_CORNER_CUT_AT_45.md` is a Draft. It has not been through the review loop, and no mathematician has read it.
12. **Open.** The two covers of `spikes/0005-cover-loop` (0.107752, and 0.109077 with no flips) rest on its `ARGUMENT.md`, which has not been through the review loop and which no mathematician has read.
   Their trees are in its `certificates/`, on this machine only. The second checker has tested only 1 leaf in 200 of the tree for 0.109077: `./queue.sh 2 2` goes on with the rest.
   The same pentagon at the goal 0.985 is proved in Lean to be a cover of area less than 0.10996 (`docs/0009_LEAN_COVER_RESULT.md`), which does not rest on `ARGUMENT.md`.
13. **Open.** The Lean proof of the small cover stops at 0.10996. By the kernel's time for a leaf (about 25 ms), 0.108186 with 943,441 leaves would take about 7 hours of processor time and 0.107752 about 19, and the sources about 180 and 530 MB, which is too much for git as they are.
   The hexagon of item 15 is smaller than both and is proved, so nothing is gained by going on.
14. **Open.** `lean/formalization.yaml` and the registry's workflow name only the lower bound. If a small cover is to be submitted too (`docs/0011`, or `docs/0009`), both need it added.
15. **Closed** 2026-12-31: a cover of area less than 0.1075 is proved in Lean (`docs/0011_LEAN_TWO_CUTS_RESULT.md`), from the 6,750 leaves of `TWO.md` in the sister repo `closed-worm-criterion`.
16. **Open.** The smallest cover known here, 0.106901, is in the sister repo (`SECOND_DIP.md`). Its checker uses floating point with a margin of 1e-6, and no mathematician has read it.
   In Lean, 0.107046 of the same repo comes first: it has about 11 times as many leaves as the 0.1075 proved here, by the same kind of argument, but its file was not kept.
