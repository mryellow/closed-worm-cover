# 0001: Why a closed search is a lower bound

**Status:** Draft

The argument that a finished search over placements bounds the area of every convex cover of closed curves of length 1. What is written
down and checked by program is `docs/0002_CERTIFICATE_AND_CHECKER.md`.

## 1. Decided here

- The claim, and the curves it rests on (§2).
- The placements that have to be searched (§3).
- The lower bound used on a box of placements (§4 to §7).
- What rounding the turned bodies costs (§8).

## 2. The claim

Let r = 1/(2π). `D` is the disc of radius r. `B1` is the segment of length 1/2, and `B2, .., Bn` are convex polygons of perimeter 1,
each with a mirror line and with the origin inside. Each bounds a closed curve of length 1; the segment is traversed twice.

A convex cover S contains a congruent copy of each, so it contains their convex hull. **If every placement of the bodies has a hull of
area more than A, every convex cover has area more than A.** A flip of a body with a mirror line is also a turn, so the bound is the same
whether or not a cover may use flips.

Notation: a × b = a_x b_y − a_y b_x. J is the quarter turn anticlockwise and R(φ) the turn by φ. Body b at a placement has its origin at
t_b and is turned by θ_b, so its vertices are t_b + R(θ_b)v.

## 3. The placements searched

Move the picture so that D is centred at 0, then turn it so that B1 is horizontal. That fixes θ_1 = 0.

- **First quadrant.** Reflection in either axis keeps D, keeps B1 horizontal, and takes each other body to a turned copy of itself.
  So t_1 may be taken with both coordinates at least 0.
- **Angles.** Turning a body through its own symmetry changes nothing, so |θ_b| ≤ π/4 is enough for the square, |θ_b| ≤ π/2 for a
  rectangle, and |θ_b| ≤ π for any other body.
- **Shifts.** Let 0 < r₀ ≤ r, and let m_b be the least distance of a vertex of b from its origin. The origin is inside the body, so
  some vertex v has t_b · R(θ_b)v ≥ 0, and that vertex is at distance at least s = √(|t_b|² + m_b²) from 0. The hull of the disc of
  radius r₀ and one point at distance s > r₀ has area r₀²(π − arccos(r₀/s)) + r₀√(s² − r₀²), which increases with s. Since
  arccos x ≤ π/2 − x for x in [0, 1], that is at least e(s) = r₀²(π/2 + r₀/s) + r₀√(s² − r₀²). So if e(√(U_b² + m_b²)) > A, every
  placement with |t_b| ≥ U_b has area more than A, and |t_b| < U_b may be taken.

What is left lies in one box. The polygons of §4 also use a fixed set of points of D. They are chosen after the picture has been turned,
so they cost no variable.

## 4. A polygon followed through a box

"The hull" is that of D and the other bodies, so it contains 0. Take a list p_1, .., p_k of vertices of the bodies and points of D, and
let them move with the placement z; a point of D stays still. Write
P(z) = ½ Σ p_i(z) × p_{i+1}(z), indices cyclic.

**Lemma 1.** Suppose p_i(z) × p_{i+1}(z) > 0 for every i and every z in a box, and that at one placement z* of the box exactly one i has
y(p_i) < 0 ≤ y(p_{i+1}). Then P(z) is at most the hull's area at every z in the box.

*Proof.* Let α_i(z) in (0, π) be the angle from p_i to p_{i+1}; it is in that range because the cross product is positive. Σ α_i is a
multiple of 2π and continuous in z, so it is constant on the box. It is 2π times the number of steps that reach or pass the
direction of the positive x axis. A step of less than π does so exactly when it goes from y < 0 to y ≥ 0, so at z* there is one such
step and the sum is 2π. The triangles 0 p_i p_{i+1} then lie in sectors that do not overlap. Each lies in the hull, which contains 0. P(z) is the sum of
their areas. ∎

Nothing is assumed about where the list came from. In particular it need not be the hull's own vertices.

**Checking the condition.** Let a point p of body b move by at most d_p = |τ| + η|v| over the box, where |τ| is the greatest shift from
the box's centre and η the half-width of its angle. For points of different bodies, p × q changes by at most
|p|d_q + |q|d_p + d_p d_q, with p and q taken at the centre. For two points of one body with difference u, it changes by at most
|u|(|τ| + |t|η). The list is used only if every product at the centre is greater than its change. Otherwise the search
drops a vertex and tries again.

## 5. Expansion at the centre

Let τ_b and φ_b be the changes from the centre, with half-widths h. For any v,

- R(φ)v = v + φJv + e₂ with |e₂| ≤ φ²|v|/2,
- R(φ)v = v + φJv − ½φ²v + e₃ with |e₃| ≤ |φ|³|v|/6.

**Different bodies,** p = t_a + v and q = t_b + s at the centre. The terms of p × q of first order are
τ_a × q − φ_a q·v + p × τ_b + φ_b p·s. Those of second order are
τ_a × τ_b + φ_b τ_a·s − φ_a v·τ_b + φ_a φ_b v × s − ½φ_a² v × q − ½φ_b² p × s.
With ℓ_p = |τ_a| + η_a|v| and ℓ_q likewise, the rest is at most
|p|η_b³|s|/6 + |q|η_a³|v|/6 + ℓ_p η_b²|s|/2 + ℓ_q η_a²|v|/2 + η_a²η_b²|v||s|/4.

**One body,** u = q − p: p × q is t × R(φ)u, plus τ × R(φ)u, plus a constant. First order: τ × u + φ t·u. Second order:
φ τ·u − ½φ² t × u. The rest is at most |u|(|t|η³/6 + |τ|η²/2).

Adding ½ of each over the list gives P(z) ≥ P(c) + g·δ + Σ_{i≤j} Q_ij δ_i δ_j − T, where δ is the change of the variables and T collects
the rests. So over the box

P(z) ≥ P(c) − ρ + g·δ, with ρ = Σ_{i<j} |Q_ij| h_i h_j + Σ_i max(−Q_ii, 0) h_i² + T.

## 6. Several polygons at once

If P_1, .., P_m each satisfy Lemma 1 on the box and λ_k ≥ 0 add to 1, the hull's area is at least Σ λ_k P_k(z), so at least

Σ λ_k (P_k(c) − ρ_k) − Σ_i h_i |Σ_k λ_k g_{k,i}|.

This holds for any such λ. How λ is chosen, which polygons are tried and which variable is split affect only the time taken.

## 7. The search

A box is closed when some bound of §4 to §6 is more than A. Otherwise it is cut in half across one variable, and both halves are searched.
Halves are closed boxes that cover their parent, so when no box is left, every placement of §3 has a hull of area more than A.

## 8. Rounded bodies

R(θ_b)v is not rational, so at a box's centre each such vertex is replaced by a rational point ṽ with |ṽ − R(θ_b)v| ≤ ε. §4 to §6 are then
applied, without further error, to D and the bodies with vertices t_b + R(φ_b)ṽ. Their hull still contains 0.

**Lemma 2.** If the hull of the rounded bodies has area at least a at some placement with every |t_b| < U_b, the hull H of the true ones has
area at least a − 4ε − 4ε², provided U_b + |v| ≤ 0.6 for every vertex v of every body b.

*Proof.* R(φ) keeps lengths and D is not rounded, so each rounded vertex is within ε of the true one, and the rounded hull lies in H + εB, B the unit disc.
H is convex and compact, so H + εB has area |H| + ε·per(H) + πε². H lies in a disc of radius 0.6, so per(H) ≤ 1.2π < 4. ∎

## 9. Not covered

Nobody but the author has checked this text. Covers that are not convex are outside the claim.

`spikes/0002-better-shapes` uses the exact arccosine, the half turn of the square but not its quarter turn, and lists taken from the
hull. Its boxes are of the kind argued here, but its arithmetic is rounded and nothing here covers that.

## Provenance

The method of a box search over placements is Brass and Sharifi's (2005), and Grechuk and Som-am's (2020, arXiv:2004.03063) for closed
curves. They bound a box by worst-case slopes, and closed the disc, the segment and one rectangle at 0.1 in 527,754,566 boxes (their
Appendix, read 2026-12-29).
