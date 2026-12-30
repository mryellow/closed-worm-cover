use cover::{*, pattern::*};
/// The inequality a leaf rests on: length(K) * R(P) >= sum w_i sum mu_j h_K(turned n_j), for curves that have nothing to do with the pattern.
#[test] fn leaf_inequality() { let mut g = Rng(3); let (mut n, mut tight, mut own_n, mut near) = (0, f64::MAX, 0, 0);
    for _ in 0..400 { let s = Shape::of_points(&random_curve(7, &mut g)); if s.phi.len() < 3 { continue; } let rels = relations(&s); let pat: Vec<Fail> = (0..1 + g.next() as usize % 7).map(|_| Fail { th: 6.28 * g.f(), flip: g.f() < 0.5, rel: g.next() as usize % rels.len() }).collect();
        let (v, w, own) = least_length(&s, &rels, &pat, f64::MAX); let forced: f64 = pat.iter().zip(&w).map(|(f, w)| w * rels[f.rel].c).sum(); let r = forced / v;
        for t in 0..40 { let k = if t == 0 { tidy(&own) } else { random_curve(2 + (g.next() % 7) as usize, &mut g) }; let k = if t == 0 { let l = length(&own); k.iter().map(|p| [p[0] * l, p[1] * l]).collect() } else { k };
            let sum: f64 = pat.iter().zip(&w).map(|(f, w)| { let q = place(&k, f.th, f.flip); let e = &rels[f.rel]; w * e.e.iter().zip(&e.mu).map(|(&j, m)| m * q.iter().map(|&p| dot(p, s.n[j])).fold(f64::MIN, f64::max)).sum::<f64>() }).sum();
            let gap = length(&k) - sum / r; tight = tight.min(gap); assert!(gap > -1e-6, "broken by {gap}"); if t == 0 { own_n += 1; if length(&k) < v * 1.001 { near += 1; } } n += 1; } }
    println!("{n} compared, least gap {tight:e}; the guiding curve is within 0.1% of the forced length in {near} of {own_n}"); assert!(n > 10000 && near * 10 > own_n * 8 && tight < 1e-3); }
/// The relations decide a fit exactly: some relation fails if and only if the largest copy has scale under 1.
#[test] fn relations_decide() { let mut g = Rng(6); let (mut yes, mut no) = (0, 0);
    for _ in 0..4000 { let s = Shape::of_points(&random_curve(7, &mut g)); if s.phi.len() < 3 { continue; } let k: Vec<P> = random_curve(5, &mut g).iter().map(|p| [p[0] * 0.5, p[1] * 0.5]).collect(); let q = place(&k, 6.28 * g.f(), g.f() < 0.5); let a: Vec<(f64, usize)> = s.n.iter().map(|&n| (q.iter().map(|&p| dot(p, n)).fold(f64::MIN, f64::max), 0)).collect();
        let l = fit_direct(&s, &a).0; if (l - 1.0).abs() < 1e-9 { continue; } let fails = relations(&s).iter().any(|r| r.e.iter().zip(&r.mu).map(|(&j, m)| m * a[j].0).sum::<f64>() > r.c); assert_eq!(fails, l < 1.0); if fails { yes += 1 } else { no += 1 } }
    println!("{yes} fail, {no} fit"); assert!(yes > 200 && no > 200); }
/// The curve that refuted the first candidate: a square of side 0.2 + 0.05 * sqrt 2 with its corners cut.
#[test] fn cut_square_does_not_fit() { let h = 0.1 + 0.05 / 2f64.sqrt(); let k = vec![[0.1, -h], [h, -0.1], [h, 0.1], [0.1, h], [-0.1, h], [-h, 0.1], [-h, -0.1], [-0.1, -h]]; assert!((length(&k) - 1.0).abs() < 1e-12);
    let s = Shape::of_points(&[[0.1818173, 0.0702954], [0.0939049, 0.1431336], [-0.2059332, 0.1605306], [-0.1984586, -0.0204088], [-0.0541173, -0.1696004], [0.1675475, -0.1795884]]);
    let l = scale(&s, &k, 60); let (w, _) = worsen(&s, &k, 200, 60); println!("cut square: scale {l:.7}, worst near it {w:.9}"); assert!(l < 0.99873 && (w - 0.998687464).abs() < 1e-6); }
