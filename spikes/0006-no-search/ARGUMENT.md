# What shifts can and cannot do

No mathematician has read this. D is the disc of radius r = 1/(2π) about 0. The other bodies K_b have a centre, stand at fixed angles, and are shifted by t_b. f(t) is the area of the hull of D and all K_b + t_b.

**Lemma 1 (one direction).** Let the shifts be t_b = u_b + s w_b v, with one direction v and any numbers w_b. Then the area is a convex function of s.

*Proof.* On a line parallel to v, the hull's upper end is the greatest of Σ λ_i (x_i · v + s w_i) over the ways to write a point of that line as a mean of points of the bodies. Those ways do not depend on s, as a shift along v keeps the line. So the upper end is a
maximum of affine functions of s, and the lower end a minimum. The chord is convex in s, the set of lines met does not depend on s, and the area is the integral of the chord. ∎ (This is known as a shadow system, after Rogers and Shephard. No source was read for it here.)

**Corollary.** f(−t) = f(t), because every body has a centre. So if all t_b are parallel, f(t) ≥ f(0). With D and one other body that is every placement: **the hull of D and one body with a centre is least when they are concentric.** For the segment this
gives r²(π − 2 arccos 4r) + 2r√(1/16 − r²) = 0.0963296, with no search.

**Lemma 2 (all directions).** Take the hull at t = 0, with finitely many points of D for its arcs. Its corners can be listed as p_1, .., p_2k with p_{i+k} = −p_i on the same body. Let b(i) be the body of p_i, and t = 0 for D. If the shifted list still meets
the conditions of Lemma 1 of `docs/0001`, then

  f(t) ≥ A₀ + Σ_{i=1..k} t_b(i) × t_b(i+1),

where A₀ is the area of the list at t = 0. The right side is exactly the area of the shifted list.

*Proof.* Its area is ½ Σ (p_i + t_b(i)) × (p_{i+1} + t_b(i+1)) over all 2k. The terms of first order are ½ Σ (t_b(i) × p_{i+1} + p_i × t_b(i+1)). Those of i and i + k cancel. The terms of second order are the same for i and i + k. ∎

**What it says.**

- Only two different bodies that are neighbours on the hull, with no arc of D between them, can gain from shifts.
- If, on half the hull, a is followed by b as often as b by a, for every pair, shifts gain nothing as long as the list is good.
- Otherwise the gain is at most the sum of |t_a × t_b|. It is of second order in the shifts, and that is why it is small near the least hull.

**What it does not say.** It holds only while the list is good, and it is no bound for large shifts. It does not remove the angles.

**Covers with a centre.** If S = −S is convex and holds K, it holds (K − K)/2 about its own centre. So a bound from below for such covers needs curves with a centre and angles only. The converse is false. S may hold (K − K)/2 and not K, so a test with
curves that have a centre does not show that S is a cover.
