# Memory

Numbered gaps. Numbers are never reused; a closed item stays, marked closed, with what closed it.

1. **Open.** The search uses ordinary floating point. Rounding has to be covered, by exact or outward-rounded arithmetic, before any
   bound is claimed (`spikes/0001-sharper-bounds`).
2. **Open.** The argument for the bound (the followed polygon's area is at most the hull's while it winds once; the size of the
   starting box; the symmetries that reduce it) is written as a sketch and has been read by nobody else.
3. **Open.** The widths 0.1421 and 0.2212 come from a short random search. Better widths, or a fifth curve, may give more. Trials of
   five curves reached about 0.1013 with little tuning, and the search has only been run on up to 8 variables.
4. **Open.** The 2020 paper has been read only through its abstract and search extracts. Its definition of a cover and its method
   have to be read in full before comparing with it in writing.
5. **Open.** Novelty rests on searches of the web, arXiv, Semantic Scholar and OpenAlex on 2026-12-29. A paper of December 2026
   (arXiv:2612.07404) still gives 0.1 as the bound and credits the 2020 paper. Ask the 2020 authors
   before claiming a record.
6. **Open.** The review loop of the other projects (`WORKFLOW.md`, Codex rounds) is not set up here. It is for the design doc of the
   rigorous search, if the owner wants one.
