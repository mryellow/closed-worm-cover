---
title: Why a finished search is a lower bound
status: Canonical
date: 2026-12-29
---

# Why a finished search is a lower bound

## 1. Scope

The mathematics by which a finished search over placements bounds the area of every convex cover of closed curves of length 1.

### 1.1 Decided here

- **D1** The claim, and the curves it rests on (§2).
- **D2** The placements that have to be searched (§3).
- **D3** The lower bound used on a box of placements (§4 to §6).
- **D4** How boxes are divided, and what a finished search shows (§7).
- **D5** What replacing irrational points by rational ones costs (§8).

### 1.2 Not decided here

- Which curves, target and boxes are used, and how a program tests the conditions stated here: `docs/0002`.
- Covers that are not convex.

## 2. The claim

Let r = 1/(2π). D is the closed disc of radius r. B_1 is the segment of length 1/2, with its origin at its midpoint. B_2, .., B_n are
convex polygons of perimeter 1, each with a mirror line through its origin, and with the origin inside; the origin of a rectangle is
its centre. Each is bounded by a closed curve of length 1; the segment is traversed twice.

**Claim.** If the convex hull of D, B_1, .., B_n has area more than A however they are placed, every convex cover has area more than A.

A convex cover S contains a congruent copy of each curve, so it contains the convex hull of those copies, which is the hull of the bodies so
placed. A flip of a body with a mirror line is also a turn, so the claim is the same whether or not a cover may use flips.

Notation: a × b = a_x b_y − a_y b_x and a · b is the scalar product. R(φ) is the turn by φ anticlockwise, and J = R(π/2). A vertex of
body b is at t_b + R(θ_b)v, where v is its place in the body's own frame. "The hull" is that of D and all the other bodies.

## 3. The placements searched

Move the picture so that D is centred at 0, then turn it so that B_1 is horizontal. That fixes θ_1 = 0, and B_1 has no angle from here on.

- **First quadrant.** Reflection in either axis keeps D, keeps B_1 horizontal, and takes each other body to a turned copy of itself.
  So both coordinates of t_1 may be taken to be at least 0.
- **Angles.** Turning a body through its own symmetry changes nothing, so |θ_b| ≤ π/4 is enough for a square, |θ_b| ≤ π/2 for any
  other rectangle, and |θ_b| ≤ π for any other body.
- **Shifts.** Let 0 < r₀ ≤ r, and let m_b be the least distance of a vertex of b from its origin. The origin is in the body, so some
  vertex has t_b · R(θ_b)v ≥ 0, and that vertex is at distance at least √(|t_b|² + m_b²) from 0. The hull of the disc of radius r₀ and
  one point at distance s > r₀ from its centre has area r₀²(π − arccos(r₀/s)) + r₀√(s² − r₀²), which increases with s. Since
  arccos x ≤ π/2 − x for x in [0, 1], that is at least

  e(s) = r₀²(π/2 + r₀/s) + r₀√(s² − r₀²).

  So if U_b ≥ 0 satisfies e(√(U_b² + m_b²)) > A, every placement with |t_b| ≥ U_b has a hull of area more than A, and only |t_b| < U_b
  has to be searched.

The placements left lie in one box: 0 ≤ x, y ≤ U_1 for B_1, and −U_b ≤ x, y ≤ U_b with the angles above for the others.

## 4. A polygon followed through a box

Take a cyclic list p_1, .., p_k, each a vertex of B_1, .., B_n or a fixed point of D, and let the vertices move with the placement z. Write
P(z) = ½ Σ p_i(z) × p_{i+1}(z).

**Lemma 1.** Suppose p_i(z) × p_{i+1}(z) > 0 for every i and every z in a box, and that at one placement z* of the box exactly one i has
y(p_i) < 0 ≤ y(p_{i+1}). Then P(z) is at most the hull's area at every z in the box.

*Proof.* Let α_i(z) in (0, π) be the angle from p_i to p_{i+1}; it is in that range because the cross product is positive. Σ α_i is a
multiple of 2π and continuous in z, so it is constant on the box. It is 2π times the number of steps that reach or pass the
direction of the positive x axis, a step that starts on it not being counted. A step of less than π does so exactly when it goes from
y < 0 to y ≥ 0, so at z* there is one such step and the sum is 2π. The triangles 0 p_i p_{i+1} then lie in sectors that overlap only in
their edges. Each triangle lies in the hull, which contains 0. P(z) is the sum of their areas. ∎

The list need not be made of the hull's own vertices.

**The condition over a box.** Let c be the box's centre, |τ_b| the greatest shift of body b from it, and η_b the half-width of its angle.
Over the box a vertex of body b moves by at most d = |τ_b| + η_b|v|, and a point of D by 0. For p and q on different bodies, p × q changes by
at most |p|d_q + |q|d_p + d_p d_q. For p and q on one body with q − p = u at the centre, it changes by at most |u|(|τ_b| + |t_b|η_b).
So the first condition holds if every product at the centre is greater than this change.

## 5. Expansion at the centre

Let τ_b and φ_b be the changes from the centre. For any v,

- R(φ)v = v + φJv + e₂ with |e₂| ≤ φ²|v|/2,
- R(φ)v = v + φJv − ½φ²v + e₃ with |e₃| ≤ |φ|³|v|/6.

Below, v and s are the vertices as turned at the centre. For a point of D, τ, φ and v are 0.

**Different bodies.** Let p = t_a + v and q = t_b + s at the centre. In p × q the terms of first order are

τ_a × q − φ_a q·v + p × τ_b + φ_b p·s,

those of second order are

τ_a × τ_b + φ_b τ_a·s − φ_a v·τ_b + φ_a φ_b v × s − ½φ_a² v × q − ½φ_b² p × s,

and with ℓ_p = |τ_a| + η_a|v| and ℓ_q = |τ_b| + η_b|s| the rest is at most

|p|η_b³|s|/6 + |q|η_a³|v|/6 + ℓ_p η_b²|s|/2 + ℓ_q η_a²|v|/2 + η_a²η_b²|v||s|/4.

**One body.** With u = q − p at the centre, p × q is (t + τ) × R(φ)u plus a constant. The terms of first order are τ × u + φ t·u, those of
second order φ τ·u − ½φ² t × u, and the rest is at most |u|(|t|η³/6 + |τ|η²/2).

**The bound.** Half the sum over the list gives P(c + δ) ≥ P(c) + g·δ + Σ_{i≤j} Q_ij δ_i δ_j − T, where δ is the change of the variables and
T is half the sum of the rests. With h the half-widths of the box and

ρ = Σ_{i<j} |Q_ij| h_i h_j + Σ_i max(−Q_ii, 0) h_i² + T,

P(c + δ) ≥ P(c) − ρ + g·δ over the box.

## 6. Several polygons at once

If P_1, .., P_m each satisfy Lemma 1 on the box, λ_k ≥ 0 and Σ λ_k = 1, the hull's area over the box is at least Σ λ_k P_k, so at least

Σ_k λ_k (P_k(c) − ρ_k) − Σ_i h_i |Σ_k λ_k g_{k,i}|.

## 7. The search

A box is closed when some bound of §6 is more than A. Otherwise it is cut in half across one variable. The halves are closed boxes that
cover their parent. So when every box is closed or cut and none is left, every placement of §3 with |t_b| < U_b for all b has a hull of area
more than A, and with §3 and §2 every convex cover has.

## 8. Rounded bodies

At a box's centre R(θ_b)v is in general irrational. Each such vertex is replaced by a rational point ṽ with |ṽ − R(θ_b)v| ≤ ε, and §4 to §6
are applied to D, B_1 and the bodies with vertices t_b + R(φ_b)ṽ, for which they hold as they stand.

**Lemma 2.** Suppose U_b + |v| ≤ 0.6 for every vertex v of every body b. If at a placement with every |t_b| < U_b the hull of the
rounded bodies has area at least a, the hull H of the true ones has area at least a − 4ε − 4ε².

*Proof.* R(φ_b) keeps lengths, so each rounded vertex is within ε of the true one, and the rounded hull lies in H + εK, where K is the
unit disc. H is convex and compact, so H + εK has area |H| + ε per(H) + πε². H lies in the disc of radius 0.6 about 0, so
per(H) ≤ 1.2π < 4. ∎

So a box is closed when the bound of §6 for the rounded bodies, less 4ε + 4ε², is more than A.

**Sine and cosine.** For every real x and n ≥ 1, cos x differs from Σ_{k<n} (−1)^k x^{2k}/(2k)! by at most x^{2n}/(2n)!, and sin x from
Σ_{k<n} (−1)^k x^{2k+1}/(2k+1)! by at most |x|^{2n+1}/(2n+1)!. If C and S are within κ of cos θ and sin θ, then C v + S Jv is within
√2 κ|v| of R(θ)v.

## 9. Observations relied on

None. The argument uses no measurement.

## 10. Provenance

- A box search over placements is the method of Brass and Sharifi (2005), and of Grechuk and Som-am (arXiv:2004.03063, read
  2026-12-29) for closed curves. They bound a box by worst-case slopes. The followed polygon, the second-order expansion and the
  average replace those slopes.
- Lists are not required to be the hull's, because that would have to be shown for each. Lemma 1 needs only what is tested.
- The rounding of turned vertices is met once, by Lemma 2, and not inside each bound, so §4 to §6 stay exact.
