# closed-worm-cover

A lower bound for convex covers of closed unit curves, a variant of Moser's worm problem.

**What is the least area of a convex shape that can cover every closed curve of length 1**, if the curves may be moved, turned and flipped?
The exact answer is not known. The best published lower bound found is 0.1. This repo holds two better ones: 0.1004, proved in Lean, and 0.1023, by an
argument on paper and a computer check of 61 million cases.

| Bound | Value | Source |
|---|---|---|
| At least | 0.1 | Grechuk and Som-am, 2020, [arXiv:2004.03063](https://arxiv.org/abs/2004.03063) |
| More than, **proved in Lean** | 0.1004 | this repo, [`lean/`](lean) and [`docs/0006_LEAN_RESULT.md`](docs/0006_LEAN_RESULT.md) |
| More than, **not yet read by a mathematician** | 0.1023 | this repo, [`docs/0004_RESULT.md`](docs/0004_RESULT.md) |
| At most | about 0.1102299 | Wichiramala, 2018, [arXiv:1801.08405](https://arxiv.org/abs/1801.08405) |

**Status.** The arguments, the programs and the Lean proof were written and reviewed with AI tools (Claude and Codex). For 0.1004, Lean checks the whole proof,
so a reader has only to agree that [`lean/Challenge.lean`](lean/Challenge.lean), which is about 40 lines, says the right thing. For 0.1023, no mathematician has checked
the argument yet, so do not cite that bound as established. Corrections are welcome.

## How it works

A cover must contain a copy of each curve, so the least hull area of a few chosen curves, over every way of placing them, is a lower
bound. The 2020 result used a circle, a segment and a rectangle. This repo uses two rectangles and a square in place of the one, and
searches with sharper bounds.

![The five curves, and the tightest arrangement of them that was found](docs/images/geometry.svg)

The search is not trusted. It writes a certificate, and a separate program in whole numbers checks it.

The Lean proof uses the curves of the 2020 result. There the certificate is part of the proof, and Lean's kernel checks it.

## Check it yourself

**The Lean proof of 0.1004.** This needs [elan](https://github.com/leanprover/elan), about 8 GB of disk for Mathlib, and a few minutes:

```bash
cd lean
lake exe cache get
LEAN_NUM_THREADS=4 lake build
printf 'import Solution\n#print axioms ConvexCover.area_gt' | lake env lean --stdin    # propext, Classical.choice, Quot.sound
```

**The checker, for 0.1.** This needs Rust 1.84 or later. It writes and checks a certificate for the bound 0.1, in a few seconds:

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
| [`lean/Challenge.lean`](lean/Challenge.lean) | the theorem that is proved in Lean |
| [`docs/0005_LEAN_PROOF.md`](docs/0005_LEAN_PROOF.md) | how that proof goes |
| [`docs/0004_RESULT.md`](docs/0004_RESULT.md) | the bound 0.1023, what it rests on, and how to check it |
| [`docs/0001_BOUND_ARGUMENT.md`](docs/0001_BOUND_ARGUMENT.md) | the mathematics |
| [`docs/0002_CERTIFICATE_AND_CHECKER.md`](docs/0002_CERTIFICATE_AND_CHECKER.md) | what is trusted, and what the checker accepts |
| [`MEMORY.md`](MEMORY.md) | what is still open |

## Licence

MIT, see [`LICENSE`](LICENSE).
