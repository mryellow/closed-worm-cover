---
title: Implementation prompt for the certificate and its checker
status: Implemented
date: 2026-12-29
---

# Implementation prompt for the certificate and its checker

Implements `docs/0002`, which rests on `docs/0001`. Numbers are in units of u = 2^-40 unless another unit is given.

## 1. What is built

| Part | Where | Trusted |
|---|---|---|
| The checker | `checker/`, a Rust program with no dependencies | yes |
| The table of the disc's points | `checker/disc96.txt`, read by both programs | no: the checker tests each point |
| The search that writes certificates | `search/`, from `spikes/0003-certificate` | no |

The table is the file as it stands, with SHA-256 `19d293cc35a55c1500bcfe3cbab1706d0c4ec98de17a68d54e8d9a42dc659753`. It has
96 ASCII lines `x y`, each ended by one newline, with a leading `-` where a number is negative. Line i, from 0, is point i, near angle 2πi/96. The hash is for the reader: the checker
does not test it, and tests every point instead.

The checker is written by someone who reads `docs/0001`, `docs/0002` and this document, and not `search/` or `spikes/`.

## 2. The files

A certificate is a directory. Any departure from this section is a refusal.

**`head`** is ASCII, one item to a line, each line ended by one newline, single spaces, numbers in decimal with no sign and no leading zero:

```text
cover-certificate 1
A <A>
segment <U>
rectangle <a> <U>
```

with one to three `rectangle` lines and nothing after them. A, every a and every U is less than 2^40.

**Bodies and variables.** Body 0 is the segment, and rectangle k, from 1, is body k. Variables 0 and 1 are x and y of the segment. Variables
3k − 1, 3k and 3k + 1 are x, y and the angle of rectangle k.

**Vertices.** Of the segment: 0 is (2^38, 0) and 1 is (−2^38, 0). Of a rectangle, with b = 2^38 − a: 0 is (a, b), 1 is (−a, b), 2 is (−a, −b) and
3 is (a, −b).

**The starting box.** The segment's x and y have centre U/2 and half-width U/2, so its U is even. A rectangle's x and y have centre 0 and
half-width U. Its angle has centre 0 and half-width 863,554,764,800 if a = 2^37, and 1,727,109,529,600 otherwise.

**`tree`** and the parts are bytes. A tree is one of:

| First byte | Then | Meaning |
|---|---|---|
| i, less than the number of variables | two trees | halve variable i. The first tree is for the half with the smaller values |
| 0x7F | nothing | a part. Allowed only in `tree`. The parts are numbered 0, 1, 2, .. in the order in which they occur there, and part n is the file `part-n`, n in decimal with no leading zero |
| 0x80 + m, 1 ≤ m ≤ 32 | m polygons | closed |

A polygon is its weight less 1, as two bytes, low byte first; the number of its items, one byte, at least 1; and its items. An item is

- one byte 0x80 + 4b + j for vertex j of body b, or
- a byte f < 96 and a byte n, 1 ≤ n ≤ 96, for the disc's points f, f + 1, .., f + n − 1, taken modulo 96.

`tree` and each part hold one tree and nothing after it. No other file is in the directory.

## 3. The checker

`check <directory> [threads]`.

- **R1** It prints one last line. That is `ACCEPTED` with A as a fraction over 2^40, its value cut to ten decimals, and the half-sides of the
  shapes; or `REFUSED` with the reason, the file and, for a tree, the place in it. The exit code is 0 only with `ACCEPTED`.
- **R2** `ACCEPTED` is printed at one place in the source, reached only when `tree` and every part have been read to the end and accepted. An
  overflow, a panic, a thread that does not finish its work, and a file that cannot be read are refusals.
- **R3** No floating-point type, no `unsafe`, and no arithmetic that wraps, saturates or drops an overflow occurs in the source. Overflow
  checks are on in every build.
- **R4** Every rounded value is rounded in the direction that `docs/0002` §3 asks, and a comment at each rounding says which way it goes.
- **R5** In a closed box all rounding together takes less than 10^-10 from the bound.
- **R6** It holds no part of the tree that it does not need, so memory does not grow with the number of parts beyond their numbers and boxes.

## 4. The tests

Test code may use floating point. Each test is shown to fail on its planted faults, by a script that makes the change in a copy of the source.
A test that samples counts what it compared, and fails if that is none.

| Test | Shows | Planted faults |
|---|---|---|
| **K1** | For random boxes, lists and weights, with A set close below and above the computed bound: at sampled placements of every accepted box, the weighted area of its lists on the rounded bodies is more than A, and so is the area of the hull of the true bodies. Both areas are from separate code | The second-order terms are left out; the rests are left out; a weight counts double |
| **K2** | A list that winds twice is refused | Condition 3 of `docs/0002` §5 is left out |
| **K3** | A list with a product that is positive at the centre and not over the box is refused | Condition 2 is tested only at the centre |
| **K4** | A small certificate that is accepted is refused after any of: a byte of `tree` or a part left out, or one added at the end; a part missing; an extra file; weights adding to one unit less; an odd half-width halved; a part named inside a part | Each test is left out in turn |
| **K5** | Sine and cosine are within κ of a calculation to 60 digits, over the whole range of angles; every turned vertex is within ε | The sums are cut to five terms; the rounding of a vertex is always down by 2 units |
| **K6** | A start with U too small by one part in 1,000 is refused; so is a U that breaks U_b + abs(v) ≤ 0.6; so is a table with one point outside the disc | Each test is left out in turn |

## 5. The search

It writes certificates in the form of §2. It closes a box only when its own bound, with weights already rounded, is more than A + 10^-9, and when each
product of a list is greater than its change over the box by 10^-9. It chooses each U as a multiple of 2^20, just above the least that passes.

## 6. Steps

| Step | Shows | If not |
|---|---|---|
| 1. The checker, passing K1 to K6 | It can refuse | Nothing else starts |
| 2. Rectangle 0.1727 at 0.1 | The published bound, with rounding covered | Find which test refuses it. The design is not loosened to pass it |
| 3. Rectangle 0.1454 and the square at 0.1016 | More than the published bound | As above |
| 4. Rectangles 0.1168 and 0.1777 and the square at 0.1023 | The result | If the check would take over a day, its parts are checked over several days |

A width w is the half-side a nearest to 2^39 w.

## 7. Provenance

- Parts are named only in `tree` and numbered in order, so each is checked once, on one box, and none can rest on itself.
- The table of the disc's points is a file and not a formula, so that the search and the checker cannot differ by a rounding.
- The count of Taylor terms and the rounding of a turned vertex are left to the checker, within κ and ε. Two checkers may place a vertex a unit
  apart, and each is right in what it accepts, because Lemma 2 of `docs/0001` holds for both.
- The checker's line is for a person to read, so R1 fixes what it says and not its form. A program goes by the exit code.
- The table is built into each program, as r₀ is, and is not an input. A changed file has no effect before the next build, and the checker tests
  the points it holds on every run.
