---
title: The certificate and its checker
status: Implemented
date: 2026-12-29
---

# The certificate and its checker

## 1. Scope

How the result of a search becomes a proof that every convex cover of closed curves of length 1 has area more than a stated A. The
mathematics is `docs/0001`.

### 1.1 Decided here

- **D1** The search is not trusted. It writes a certificate, and a separate program, the checker, accepts or refuses it (§2).
- **D2** The checker uses whole numbers only (§3).
- **D3** What the certificate holds (§4).
- **D4** What the checker accepts (§5).

### 1.2 Not decided here

- The layout of the files byte by byte, the tests of the checker, and the order of the work: the Implementation Prompt, `docs/0003`.
- How the search finds a certificate.
- Whether the checker is later proved correct in Lean.

## 2. What is trusted

`docs/0001`, this document, the checker's source, the compiler and the computer. The search, its floating point, the certificate, and
how the shapes were found are not.

The checker shares no code with the search. It is written from this document and `docs/0001`, without reading the search's source.

## 3. Numbers

A length, a coordinate, a sine or cosine, and an angle in radians is a whole number of units of u = 2^-40. A product of two of them is
exact, in units of 2^-80. Any value that is not exact is an upper or a lower bound, whichever makes the box harder to close. A
whole-number overflow refuses the certificate.

For π the checker uses 3.14159 as a lower bound and 3.1415926536 as an upper bound. Both follow from π = 16 arctan(1/5) − 4 arctan(1/239)
and the alternating series of arctan.

| Thing | Value |
|---|---|
| r₀ of `docs/0001` §3 | 174,992,710,000 units. This is less than r because 2 × 3.1415926536 × 174,992,710,000 < 2^40 |
| Fixed points of D | a table of 96 whole-number points, each tested to satisfy x² + y² ≤ r₀² |
| B_1 | vertices (±2^38, 0), so its length is 1/2 |
| Other bodies | rectangles about their centres, with half-sides a and 2^38 − a, 0 < a < 2^38, so the perimeter is exactly 1 |
| Turned vertex ṽ | from the sums of `docs/0001` §8, taken far enough that κ ≤ u, and rounded to the nearest unit. |v| < 0.26, so ε = 2u |

## 4. The certificate

- **Head.** A, which for a decimal target is the next whole number of units above it; the half-side a of each rectangle; and U_b for each body. All are in units of u.
- **Tree.** For each box, in depth-first order, one of: the variable to halve; closed; or the name of a part. A part is a file of its own
  that holds the tree under that box, so that parts can be checked at the same time.
- **Closed box.** One or more polygons, each a weight in units of 2^-16 and a list. An item of a list is a vertex of a body or one of the fixed
  points of D.

It holds no coordinates of boxes, no widths and no areas. The checker works them out.

## 5. What the checker accepts

**The start.** For each body, U_b ≥ 0, e(√(U_b² + m_b²)) > A, with the lower bound for the π in e, and U_b + |v| ≤ 0.6 for every vertex
v. The starting box is that of `docs/0001` §3, with half-width H_b for the angles: a constant, at least π/4 for a square and at least
π/2 for any other rectangle by the upper bound of π. Its centre and half-widths are whole numbers of units.

**A halved box.** The half-width of its variable is even. The halves are worked out from the box.

**A closed box.** With centre c:

1. The weights are positive and add to exactly 2^16.
2. In each list, every product p_i × p_{i+1} at c is greater than the change that `docs/0001` §4 allows it over the box.
3. In each list, exactly one i has y(p_i) < 0 ≤ y(p_{i+1}) at c.
4. The bound of `docs/0001` §6, less 4ε + 4ε², is greater than A.

**The end.** Every file is read to its end with nothing left over, and every part named has been accepted. Then, and only then, the checker
prints that every convex cover has area more than A, with the shapes. Anything else is a refusal.

## 6. Observations relied on

- By sampled estimate, a certificate for two rectangles and a square near 0.1023 is about 0.5 GB, small enough to keep and publish. In the
  samples no variable was halved more than 10 times: `spikes/0003-certificate`.
- The search for those shapes finishes at 0.1023 in floating point: `spikes/0002-better-shapes`.

## 7. Provenance

- The search is not trusted, because rounding outwards inside it would make all of it part of the proof.
- The certificate holds no coordinates or areas, because each would need a test of its own.
- Angles are not given by rational points of the circle. That would avoid sines, but the halves of a box would not be equal.
- The checker does not test the size of the gap that the search leaves for rounding. The gap can only make a certificate fail.
