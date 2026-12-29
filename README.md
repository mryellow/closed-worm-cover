# closed-worm-cover

A lower bound for convex covers of closed unit curves, a variant of Moser's worm problem.

**What is the least area of a convex shape that can cover every closed curve of length 1**, if the curves may be moved, turned and flipped?
The exact answer is not known. This repo raises the lower bound from 0.1 to 0.1023, by an argument on paper and a computer check of 61 million
cases.

| Bound | Value | Source |
|---|---|---|
| At least | 0.1 | Grechuk and Som-am, 2020, [arXiv:2004.03063](https://arxiv.org/abs/2004.03063) |
| At least, **not yet read by a mathematician** | 0.1023 | this repo, [`docs/0004_RESULT.md`](docs/0004_RESULT.md) |
| At most | about 0.1102299 | Wichiramala, 2018, [arXiv:1801.08405](https://arxiv.org/abs/1801.08405) |

**Status.** The argument and the programs were written and reviewed with AI tools (Claude and Codex). No mathematician has checked the argument yet, so do
not cite the bound as established. Corrections are welcome.

## How it works

A cover must contain a copy of each curve, so the least hull area of a few chosen curves, over every way of placing them, is a lower
bound. The 2020 result used a circle, a segment and a rectangle. This repo uses two rectangles and a square in place of the one, and
searches with sharper bounds.

![The five curves, and the tightest arrangement of them that was found](docs/images/geometry.svg)

The search is not trusted. It writes a certificate, and a separate program in whole numbers checks it.

## Check it yourself

This needs Rust 1.84 or later. It writes and checks a certificate for the bound 0.1, in a few seconds:

```bash
cargo build --release --manifest-path search/Cargo.toml
cargo build --release --manifest-path checker/Cargo.toml
search/target/release/search certificates/0.1000 0.1 4 0.1727
checker/target/release/check certificates/0.1000
```

The certificate for 0.1023 takes about 16 minutes to write, 2 minutes to check, and 1.1 GB of disk. The commands are in
[`docs/0004_RESULT.md`](docs/0004_RESULT.md).

## Where to read

| Read | For |
|---|---|
| [`docs/0004_RESULT.md`](docs/0004_RESULT.md) | the result, what it rests on, and how to check it |
| [`docs/0001_BOUND_ARGUMENT.md`](docs/0001_BOUND_ARGUMENT.md) | the mathematics |
| [`docs/0002_CERTIFICATE_AND_CHECKER.md`](docs/0002_CERTIFICATE_AND_CHECKER.md) | what is trusted, and what the checker accepts |
| [`MEMORY.md`](MEMORY.md) | what is still open |

## Licence

MIT, see [`LICENSE`](LICENSE).
