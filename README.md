# something-useful

An open problem in plane geometry: **what is the least area of a convex shape that can cover every closed curve of length 1**, if
the curves may be moved, turned and flipped?

| Bound | Value | Source |
|---|---|---|
| At least | 0.1 | Grechuk and Som-am, 2020, [arXiv:2004.03063](https://arxiv.org/abs/2004.03063) |
| At least, **not yet read by a mathematician** | 0.1023 | this repo, [`docs/0004_RESULT.md`](docs/0004_RESULT.md) |
| At most | about 0.1102299 | Wichiramala, 2018, [arXiv:1801.08405](https://arxiv.org/abs/1801.08405) |

A cover must contain a copy of each curve, so the least hull area of a few chosen curves, over every way of placing them, is a lower
bound. The 2020 result used a circle, a segment and a rectangle. This repo uses two rectangles and a square in place of the one, and
searches with sharper bounds.

![The five curves, and the tightest arrangement of them that was found](docs/images/geometry.svg)

The search is not trusted. It writes a certificate, and a separate program in whole numbers checks it.

| Read | For |
|---|---|
| [`docs/0004_RESULT.md`](docs/0004_RESULT.md) | the result, what it rests on, and how to check it |
| [`docs/0001_BOUND_ARGUMENT.md`](docs/0001_BOUND_ARGUMENT.md) | the mathematics |
| [`docs/0002_CERTIFICATE_AND_CHECKER.md`](docs/0002_CERTIFICATE_AND_CHECKER.md) | what is trusted, and what the checker accepts |
| [`MEMORY.md`](MEMORY.md) | what is still open |
