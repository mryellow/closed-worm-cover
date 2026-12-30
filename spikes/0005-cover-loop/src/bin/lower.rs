//! lower <secs> <seed> <threads> <extra edges> <hex | rand | x,y x,y ..>: lowers |S|/scale^2 over polygons, against a growing list of curves.
use cover::{*, save::*};
fn main() {
    let a: Vec<String> = std::env::args().collect(); let secs: f64 = a[1].parse().unwrap(); let seed: u64 = a[2].parse().unwrap(); let th: usize = a[3].parse().unwrap(); let extra: usize = a[4].parse().unwrap(); let t0 = std::time::Instant::now(); let mut g = Rng(seed * 31 + 7);
    let pts: Vec<P> = match a[5].as_str() { "hex" => { let r = std::f64::consts::FRAC_1_PI; let l = (0.25 - r * r).sqrt(); let (s, t, s2) = (0.1420171, 0.1481552, 0.0617141); let t2 = t / s * s2; vec![[s, 0.0], [l, 0.0], [l, r - t2], [l - s2, r], [0.0, r], [0.0, t]] }
        "rand" => random_curve(6 + (g.next() % 4) as usize, &mut g).iter().map(|p| [1.4 * p[0], 1.4 * p[1]]).collect(), _ => a[5..].iter().map(|p| { let q: Vec<f64> = p.split(',').map(|x| x.parse().unwrap()).collect(); [q[0], q[1]] }).collect() };
    let mut s = Shape::of_points(&pts);
    for _ in 0..extra { let c = s.points(); let i = g.next() as usize % c.len(); let (p, q, r) = (c[(i + c.len() - 1) % c.len()], c[i], c[(i + 1) % c.len()]); let d: f64 = 0.004; let u = |z: P| { let w = sub(z, q); let n = norm(w); let k = d.min(0.3 * n) / n; [q[0] + k * w[0], q[1] + k * w[1]] }; let mut v = c.clone(); v.splice(i..=i, [u(p), u(r)]); s = Shape::of_points(&v); }
    if a[5] != "rand" { for p in s.phi.iter_mut() { *p += 1e-4 * g.gauss(); } s = Shape::new(s.phi.iter().cloned().zip(s.c.iter().cloned()).collect()); }
    let mut ks: Vec<Vec<P>> = vec![regular(48), segment()]; let mut best = (9.0, s.clone(), vec![]); let mut round = 0;
    let row = |s: &Shape| -> Vec<f64> { s.phi.iter().zip(&s.c).flat_map(|(a, b)| [*a, *b]).collect() }; let back = |v: &[f64]| Shape { phi: v.chunks(2).map(|p| p[0]).collect(), c: v.chunks(2).map(|p| p[1]).collect(), n: v.chunks(2).map(|p| [p[0].cos(), p[0].sin()]).collect() };
    let sv = Save::new(&["NOFLIP"]); let mut before = 0.0; if let Some(r) = sv.read() { before = r[0][0]; round = r[0][1] as u64; s = back(&r[1]); best = (r[0][2], back(&r[2]), vec![]); ks = r[3..].iter().map(|k| pairs(k)).collect(); } let el = || before + t0.elapsed().as_secs_f64();
    while el() < secs { let mut r = vec![vec![el(), round as f64, best.0], row(&s), row(&best.1)]; r.extend(ks.iter().map(|k| flat(k))); sv.write(&r); round += 1;
        let e = escape(&s, &ks, 50, 60, 120, th, seed * 1000 + round); let up = s.area() / e[0].0.powi(2); if up < best.0 { best = (up, s.clone(), e.iter().take_while(|x| x.0 < e[0].0 + 1e-5).cloned().collect()); }
        if round % 10 == 1 { println!("{round:3} {:4.0}s curves {:2} edges {} above {up:.7} best {:.7}", el(), ks.len(), s.corners().len(), best.0); }
        // the list: the worst curves of this round and those still near the limit
        let lim = e[0].0 * 1.01; let mut nk = vec![regular(48), segment()]; for (l, k) in e { if l < lim && nk.len() < 60 && nk.iter().all(|q| q.len() != k.len() || q.iter().zip(&k).any(|(a, b)| norm(sub(*a, *b)) > 1e-4)) { nk.push(k); } } ks = nk;
        // stay near the best shape: a step back when the list was too short to hold it
        if up > best.0 * 1.002 { s = best.1.clone(); } s = improve(&s, &ks, 12, 120, 1e-3).1; }
    let e = escape(&best.1, &ks, 600, 200, 240, th, seed + 77); let up = best.1.area() / e[0].0.powi(2); println!("FINAL {up:.8} (in the run {:.8}) scale {:.7} by a curve of {} corners", best.0, e[0].0, e[0].1.len());
    let z = e[0].0; println!("SHAPE {up:.8} {}", best.1.points().iter().map(|p| format!("{:.7},{:.7}", p[0] / z, p[1] / z)).collect::<Vec<_>>().join(" ")); sv.done();
}
