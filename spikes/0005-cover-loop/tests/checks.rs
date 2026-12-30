use cover::*;
const PIR: f64 = std::f64::consts::FRAC_1_PI;
fn hexagon(swap: bool) -> Shape { let (l, w) = ((0.25 - PIR * PIR).sqrt(), PIR); let (l, w) = if swap { (w, l) } else { (l, w) }; let (s, t, s2) = (0.1420171, 0.1481552, 0.0617141); let t2 = t / s * s2;
    Shape::of_points(&[[s, 0.0], [l, 0.0], [l, w - t2], [l - s2, w], [0.0, w], [0.0, t]]) }
#[test] fn c1_fit_agrees_with_direct() { let mut g = Rng(5); let mut n = 0; let mut worst = 0.0f64;
    for _ in 0..3000 { let s = Shape::of_points(&random_curve(4 + (g.next() % 8) as usize, &mut g)); let k = random_curve(3 + (g.next() % 6) as usize, &mut g); let th = 6.3 * g.f(); let mut b = [0, 1, 2];
        let j = (1..s.phi.len()).find(|&j| s.phi[j] - s.phi[0] >= std::f64::consts::PI).unwrap(); b[1] = j - 1; b[2] = j; if j < 2 { continue; }
        let f = fit_at(&s, &k, th, g.f() < 0.5, &mut b); let w = place(&k, f.th, f.flip); let a: Vec<(f64, usize)> = s.n.iter().map(|&n| (w.iter().map(|&v| dot(n, v)).fold(f64::MIN, f64::max), 0)).collect();
        worst = worst.max((f.lam - fit_direct(&s, &a).0).abs() / f.lam); for j in 0..s.n.len() { assert!(f.lam * a[j].0 + dot(s.n[j], f.t) <= s.c[j] + 1e-9); } n += 1; }
    println!("{n} fits, worst difference {worst:e}"); assert!(n > 2500 && worst < 1e-9); }
#[test] fn c2_published_covers() { let l = (0.25 - PIR * PIR).sqrt(); let r = Shape::of_points(&[[0.0, 0.0], [l, 0.0], [l, PIR], [0.0, PIR]]); let mut seen = vec![];
    for (name, s, a) in [("rectangle", r, 0.12274), ("hexagon", hexagon(false), 0.11023), ("hexagon, sides swapped", hexagon(true), 0.11023)] { let e = escape(&s, &[segment(), regular(48)], 200, 200, 180, 4, 1); println!("{name}: area {:.7} scale {:.7} corners {}", s.area(), e[0].0, e[0].1.len()); println!("   next: {:?}", e.iter().filter(|x| x.1.len() > 2).step_by(6).take(8).map(|x| (format!("{:.6}", x.0), x.1.len())).collect::<Vec<_>>()); assert!((s.area() - a).abs() < 1e-5); seen.push(e[0].0); }
    assert!((seen[0] - 1.0).abs() < 1e-4); assert!((seen[1].max(seen[2]) - 1.0).abs() < 1e-4); }
#[test] fn c3_known_hulls() { let d = regular(240);
    for (k, want, tol) in [(vec![d.clone(), segment()], 0.0963304, 1e-5), (vec![d.clone(), segment(), rect(0.1727)], 0.10044, 1e-5), (vec![d.clone(), segment(), rect(0.1168), rect(0.1777), rect(0.25)], 0.102399965, 1e-5)] {
        let s = Set { k }; let v = s.least(&[], 1500, 4, 3); println!("{:.8} want {want}; within 1e-7 of it: {}", v[0].0, v.iter().filter(|x| x.0 < v[0].0 + 1e-7).count()); assert!((v[0].0 - want).abs() < tol); } }
#[test] fn c4_slopes() { let mut g = Rng(9); let s = hexagon(false); let mut n = 0; let mut worst = [0.0f64; 3]; let h = 1e-6;
    for _ in 0..60 { let k = random_curve(6, &mut g); let (f, d) = curve_slopes(&s, &k, 180, 0.0); let u: Vec<f64> = (0..12).map(|_| g.gauss()).collect(); let mv = |e: f64| k.iter().enumerate().map(|(i, v)| [v[0] + e * u[2 * i], v[1] + e * u[2 * i + 1]]).collect::<Vec<_>>();
        let val = |k: &[P]| scale(&s, k, 180) * length(k); let num = (val(&mv(h)) - val(&mv(-h))) / (2.0 * h); let an: f64 = d[0].iter().zip(&u).map(|(a, b)| a * b).sum(); worst[0] = worst[0].max((num - an).abs()); let _ = f;
        let s = Shape::of_points(&random_curve(7, &mut g)); let m = s.phi.len(); let (_, d) = shape_slopes(&s, &[k.clone()], 180); let u: Vec<f64> = (0..2 * m).map(|_| g.gauss()).collect(); let mv = |e: f64| Shape::new((0..m).map(|j| (s.phi[j] + e * u[2 * j], s.c[j] + e * u[2 * j + 1])).collect()); let val = |s: &Shape| s.area() / scale(s, &k, 180).powi(2);
        let num = (val(&mv(h)) - val(&mv(-h))) / (2.0 * h); let an: f64 = d[0].iter().zip(&u).map(|(a, b)| a * b).sum(); worst[1] = worst[1].max((num - an).abs());
        let set = Set { k: vec![regular(30), segment(), k.clone()] }; let x: Vec<f64> = (0..6).map(|_| 0.2 * g.gauss()).collect(); let u: Vec<f64> = (0..6).map(|_| g.gauss()).collect(); let mut d = vec![0.0; 6]; set.eval(&x, 4, &mut d); let mut z = vec![0.0; 6];
        let mut at = |e: f64| set.eval(&x.iter().zip(&u).map(|(a, b)| a + e * b).collect::<Vec<_>>(), 4, &mut z); let num = (at(h) - at(-h)) / (2.0 * h); let an: f64 = d.iter().zip(&u).map(|(a, b)| a * b).sum(); worst[2] = worst[2].max((num - an).abs()); n += 1; }
    println!("{n} of each, worst {worst:?}"); assert!(n == 60 && worst.iter().all(|&w| w < 1e-3)); }
/// On the hexagon, whose edges include parallel pairs, a slope may jump. Forward and backward differences are compared with the slope.
#[test] fn c4_parallel_edges() { let mut g = Rng(4); let s = hexagon(false); let h = 1e-6; let (mut jump, mut smooth, mut bad) = (0, 0, 0);
    for _ in 0..200 { let k = random_curve(6, &mut g); let (f, d) = shape_slopes(&s, &[k.clone()], 180); let u: Vec<f64> = (0..12).map(|_| g.gauss()).collect(); let an: f64 = d[0].iter().zip(&u).map(|(a, b)| a * b).sum();
        let val = |e: f64| { let s = Shape::new((0..6).map(|j| (s.phi[j] + e * u[2 * j], s.c[j] + e * u[2 * j + 1])).collect()); s.area() / scale(&s, &k, 180).powi(2) }; let (a, b) = ((val(h) - f[0]) / h, (f[0] - val(-h)) / h);
        if (a - b).abs() > 1e-3 { jump += 1; } else { smooth += 1; if (a - an).abs() > 1e-3 { bad += 1; } } }
    println!("hexagon: {smooth} smooth ({bad} wrong), {jump} with a jump"); assert!(bad == 0 && smooth > 0); }
/// The best scale against a slow scan of angles, on shapes with parallel edges, thin shapes and segments. `grid` changes nothing.
#[test] fn c5_best_angle_is_not_missed() { let mut g = Rng(8); let (mut n, mut low, mut grids, mut below) = (0, 0.0f64, 0.0f64, 0.0f64); let l = (0.25 - PIR * PIR).sqrt(); let r = Shape::of_points(&[[0.0, 0.0], [l, 0.0], [l, PIR], [0.0, PIR]]);
    for i in 0..900 { let s = match i % 3 { 0 => r.clone(), 1 => hexagon(false), _ => Shape::of_points(&random_curve(7, &mut g)) }; if s.phi.len() < 3 { continue; } let k = match i % 5 { 0 => segment(), 1 => rect(0.25 * g.f()), _ => random_curve(6, &mut g) };
        let p = peaks(&s, &k, 120, 1e-9); assert!(!p.is_empty(), "{i}: no peak"); let q = peaks(&s, &k, 24, 1e-9); assert!(!q.is_empty(), "{i}: no peak on the coarse grid"); grids = grids.max((p[0].lam - q[0].lam).abs());
        let mut top = 0.0f64; for flip in [false, true] { for q in 0..3000 { let w = place(&k, q as f64 * 6.283185307 / 3000.0, flip); let a: Vec<(f64, usize)> = s.n.iter().map(|&n| (w.iter().map(|&v| dot(n, v)).fold(f64::MIN, f64::max), 0)).collect(); top = top.max(fit_direct(&s, &a).0); } }
        low = low.max(top - p[0].lam); below = below.max(p[0].lam - top); n += 1; }
    println!("{n} compared: direct scan above by {low:e}, under by {below:e}, grids differ by {grids:e}"); assert!(n > 800 && low < 1e-9 && grids < 1e-9); }
