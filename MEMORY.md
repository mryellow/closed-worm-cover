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
