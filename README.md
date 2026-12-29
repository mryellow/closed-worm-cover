# something-useful

An open problem in plane geometry: **what is the least area of a convex shape that can cover every closed curve of length 1**, if
the curves may be moved, turned and flipped?

| Bound | Value | Source |
|---|---|---|
| At least | 0.1 | Grechuk and Som-am, 2020, [arXiv:2004.03063](https://arxiv.org/abs/2004.03063) |
| At least, **numerical evidence only** | 0.1023 | this repo, [`spikes/0002-better-shapes`](spikes/0002-better-shapes/README.md) |
| At most | about 0.1102299 | Wichiramala, 2018, [arXiv:1801.08405](https://arxiv.org/abs/1801.08405) |

A cover must contain a copy of each curve, so the least hull area of a few chosen curves, over every way of placing them, is a lower
bound. The 2020 result used a circle, a segment and a rectangle. This repo uses two rectangles and a square instead of the one rectangle, and searches with sharper bounds
([`docs/0001_BOUND_ARGUMENT.md`](docs/0001_BOUND_ARGUMENT.md)).

Nothing here is proved yet. [`docs/0002_CERTIFICATE_AND_CHECKER.md`](docs/0002_CERTIFICATE_AND_CHECKER.md) is the design for getting from
the search to a proof, and [`MEMORY.md`](MEMORY.md) lists what is missing.
