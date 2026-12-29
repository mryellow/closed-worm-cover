---
title: The bound 0.1023, and how to check it
status: Closed
date: 2026-12-29
---

# The bound 0.1023, and how to check it

## 1. The result

**Every convex set that contains a congruent copy of every closed curve of length 1 has area more than 112,480,039,522 / 2^40, which is more
than 0.1023.** Flips may be used or not.

It follows from five curves: the circle, the doubled segment, two rectangles of widths about 0.1168 and 0.1777, and the square. The proof is
`docs/0001`, `docs/0002`, the program in `checker/`, and a certificate that it accepts.

**What it rests on.** The argument and the program have been reviewed by Codex rounds and by tests. No mathematician has read them, so this is not
yet to be called an established result.

## 2. The certificates

| Bound | Rectangles, by width | Boxes | Bytes | Writing it | Checking it |
|---|---|---|---|---|---|
| 0.1 | 0.1727 | 5,101 | 42,464 | 0.1 s | 0.04 s |
| 0.1016 | 0.1454 and the square | 866,253 | 12,036,036 | 8 s | 7 s, one thread |
| 0.1023 | 0.1168, 0.1777 and the square | 60,977,603 | 868,472,275 | 16 min | 73 s to 108 s |

Times are for 10 threads of an i5-10400F, the first two being one file each and so one thread for the check. The certificates are not in the repository.
The SHA-256 of the list of the files' SHA-256 hashes, sorted by name:

| Bound | Hash |
|---|---|
| 0.1 | `7d0aa7360e7ff5ad5357ba19bd39b243b40b0ab4ca7dd7afbb635d84d33707bb` |
| 0.1016 | `643e3218afd729e87c003f98062c794bdbe5c95097e37d8830b536b9e0d1076c` |
| 0.1023 | `ef8652b8b7fb8d5de81deaf8a0adff80d81fe9d379c3a1fa7f5103b14fe1bf18` |

The proof does not need the same bytes. Any certificate that the checker accepts will do.

## 3. How to check it

```bash
cargo build --release --manifest-path search/Cargo.toml
cargo build --release --manifest-path checker/Cargo.toml
FLOOR=0.1 REACH=4 search/target/release/search certificates/0.1023 0.1023 10 0.1168 0.1777 0.25   # about 16 minutes, 1.1 GB of disk
checker/target/release/check certificates/0.1023 10                                               # about 2 minutes
(cd checker && cargo test && python3 planted.py)                                                  # the checker's own tests
```

The smaller ones: `search certificates/0.1000 0.1 10 0.1727`, and with the same two settings `search certificates/0.1016 0.1016 10 0.1454 0.25`.

## 4. Closure of the implementation

- **Tests.** 13 tests of the checker pass, none failed before, and two timing helpers are not run by default. All 28 planted faults are found. No planted
  fault covers the allowance 4ε + 4ε², which was checked by reading.
- **Refusals on the real certificates.** One changed byte in one part, a missing part, and a higher A are each refused.
- **Deviations.** The checker's source is 669 lines in seven files. It refuses a half-side of 0, as `docs/0002` §3 asks. The place it prints is where
  the tree being read began.
- **Independence.** The checker was written by an agent given the three documents and the table, and told not to look at the search. One change
  after review, to how a tree is read, was made by the author of the search.

## 5. Observations relied on

- The bound published before is 0.1: arXiv:2004.03063, read 2026-12-29.
