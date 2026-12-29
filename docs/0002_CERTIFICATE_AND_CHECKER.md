# 0002: The certificate and its checker

**Status:** Draft

How a search result becomes a proof that every convex cover of closed curves of length 1 has area more than A. The mathematics is
`docs/0001_BOUND_ARGUMENT.md`.

## 1. Scope

### 1.1 Decided here

- **D1** The search is not trusted. It writes a certificate, and a separate program checks it (§2).
- **D2** The checker uses whole numbers only (§3).
- **D3** What the certificate holds (§4), and what the checker accepts (§5).
- **D4** The order of the work, and what each step must show (§7).

### 1.2 Not decided here

- Whether the checker is also proved correct in Lean (§8).
- Who reads the argument, and when the result is announced.

## 2. What is trusted

| Trusted | Not trusted |
|---|---|
| `docs/0001` and this document | The search, its floating point, and how it chooses anything |
| The checker's source, which is to stay near 300 lines | The certificate |
| The Rust compiler and the computer | How the shapes were found |

A wrong certificate can only be refused. The checker shares no code with the search, and is written from these two documents without reading
the search's source.

## 3. Numbers

A length, a coordinate, a sine or an angle in radians is a whole number of units of u = 2^-40. Products of two are exact in units of
2^-80, in 128 bits. Before a product is multiplied again it is brought back to units of u, always rounded in the direction that makes the
bound worse. A square root is a whole-number root, plus one where an upper bound is needed. The build stops the program on any overflow.

| Thing | Value |
|---|---|
| r₀, the radius used for the disc | 174,992,710,000, a constant. 2 × 3.1415926536 × r₀ < 2^40, so it is less than r |
| Points of D | 96 whole-number points near the circle. The checker tests x² + y² ≤ r₀² for each |
| Segment | vertices (±2^38, 0) |
| Rectangle | half-sides a and 2^38 − a, so its perimeter is exactly 1 for every whole a |
| Turned vertex | from Taylor sums of sine and cosine with their remainder, so that ε = 2u in Lemma 2 of `docs/0001` |

The search closes a box only at A + 10^-9. The rounding of a vertex costs less than 10^-11, and the other roundings are a few units for
each of some 65 steps of a list. The gap is there so that a true certificate is not refused. It plays no part in the proof.

## 4. The certificate

- **Head.** A, the half-side a of each rectangle, and U_b for each body, all in units of u.
- **Tree.** One byte for each box, in depth-first order: the number of the variable to halve, or "closed", or "part n". A part is a file of its
  own holding the tree under that box. Parts let the check run on several threads.
- **Closed box.** The number of polygons. For each, a weight in units of 2^-16 and a list of points, each a body's vertex or a
  run of the 96 points.

It holds no coordinates, no areas and no box sizes. The checker works all of those out, so they cannot be wrong in the file. Its size
is about 0.5 GB for the three rectangles at 0.1023 (`spikes/0003-certificate`).

## 5. What the checker accepts

**The start.** It tests e(√(U_b² + m_b²)) > A for each body, with π > 3.14159, and U_b + |v| ≤ 0.6. The first box is then
[0, U_1]² for the segment, and [−U_b, U_b]² with |θ_b| ≤ H_b for the others. H_b is a constant at least π/4 for the square and at least π/2
for any other rectangle, and a multiple of 2^20.

**A halved box.** The half-width must be even. The two halves are worked out from the parent, so the boxes cover the start by construction.

**A closed box.** All of these must hold:

1. The weights are positive and add to exactly 2^16.
2. In each list, every product p_i × p_{i+1} at the centre is greater than its change over the box (`docs/0001` §4).
3. In each list, exactly one i has y(p_i) < 0 ≤ y(p_{i+1}) at the centre.
4. The weighted bound of `docs/0001` §6, less 4ε + 4ε², is greater than A.

**The end.** Every file is read to its last byte and no further, and every part named in the tree has passed. Only then does it print the
result, with A and the shapes. In every other case it prints what failed, and where.

## 6. Checks on the checker

Each is first shown to fail on the planted fault.

| Check | Planted fault |
|---|---|
| **K1** Random boxes, lists and weights, with A set near the bound: at sampled placements of every accepted box the area is more than A. The area comes from separate code, and accepted boxes are counted | The second-order terms, then the rest, are left out |
| **K2** A list that winds twice is refused | Condition 3 is left out |
| **K3** A list that turns back inside the box is refused | Condition 2 is tested only at the centre |
| **K4** A certificate with one byte changed, a part missing, bytes left over, or weights adding to 2^16 − 1 is refused, or every box it closes passes K1 | Each test is left out in turn |
| **K5** Sine and cosine agree with a 60-digit calculation to within ε | One Taylor term is left out |
| **K6** A start with U_b too small is refused | The test is left out |

## 7. Steps

| Step | Shows | If not |
|---|---|---|
| 1. Checker, passing K1 to K6 | It can refuse | Nothing else starts |
| 2. Rectangle 0.1727 at 0.1 | The published bound, now with rounding covered | The gap of §3 or the format is wrong. Mend before going on |
| 3. Rectangle 0.1454 and the square at 0.1016 | More than the published bound | As above |
| 4. Rectangles 0.1168 and 0.1777 and the square at 0.1023 | The result | If the check would take over a day, its parts are checked over several days. 0.1020 saves only a third at best |

Step 2 is about 5,000 boxes and step 3 about a million. Step 4 is estimated at 35 to 47 million, so its search should take less than the
45 minutes of spike 0002. How long the check takes is not known until step 2.

## 8. Left for later

**A proof in Lean.** The checker's rules use only whole numbers and are few, so they can be ported. That would remove the
checker's source from what is trusted, and `docs/0001` as well if its lemmas are proved. Areas of hulls make that a large task. It is worth
deciding only once step 4 has passed.

**A higher bound.** These shapes cannot pass 0.102399965. More needs other shapes, not a better checker.

## 9. Observations relied on

- Certificate size, the cost of the margin and of rounded weights, and the quarter turn's saving: `spikes/0003-certificate`.
- That 0.1023 closes in floating point and 0.1024 does not: `spikes/0002-better-shapes`.

## Provenance

A search that is not trusted, with a small checker that is, is the usual shape of such proofs. Turned down: rounding outwards inside
the search, because the whole search would then have to be trusted; storing coordinates and areas, because each would need its own check;
and angles given by rational points of the circle, which avoid sine and cosine but make the halves of a box unequal.
