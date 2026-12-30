//! pool <secs> <seed> <edges> <mode> <start> <outfile>: lowers |S|/scale^2 with a persistent pool of locally worst curves.
//! The same command goes on where a killed run stopped (its state is in results/state). mode: none | central | mirror. start: hex | rand | file:<path> (last line whose tag matches the edge count, else last line) | x,y x,y .. in one argument.
//! check <seed> <starts> <iters> <file> : see main. Slope of a worst curve's scale in the shape = its balanced mix of tied placements (envelope rule).
use cover::{*, save::*};
use std::f64::consts::PI;
use std::io::Write;
fn threads() -> usize { std::env::var("TH").ok().and_then(|v| v.parse().ok()).unwrap_or(1) }
const GRID: usize = 24; // peaks() bounds between angles exactly, so the grid is only a start
const AN: f64 = 0.1; // angle variable = AN * phi

#[derive(Clone)]
struct Crit { k: Vec<P>, rho: f64, lam: f64, up: f64, g: Vec<f64>, ties: usize }
#[derive(Clone, Copy, PartialEq)]
enum Mode { None, Central, Mirror }

fn expand(x: &[f64], m: Mode) -> Vec<(f64, f64)> {
    let b: Vec<(f64, f64)> = x.chunks(2).map(|p| (p[0] / AN, p[1])).collect(); let mut v = b.clone();
    match m { Mode::None => {} Mode::Central => v.extend(b.iter().map(|p| (p.0 + PI, p.1))), Mode::Mirror => v.extend(b.iter().map(|p| (-p.0, p.1))) } v
}
/// The shape, and for each sorted half plane its place in the expanded list.
fn shape(x: &[f64], m: Mode) -> (Shape, Vec<usize>) {
    let e = expand(x, m); let mut o: Vec<usize> = (0..e.len()).collect(); let key = |i: usize| (e[i].0.rem_euclid(2.0 * PI), e[i].1); o.sort_by(|&a, &b| key(a).partial_cmp(&key(b)).unwrap()); (Shape::new(e), o)
}
fn reduce(g: &[P], o: &[usize], m: Mode, dim: usize) -> Vec<f64> { let mut r = vec![0.0; dim]; let half = dim / 2;
    for (s, &i) in o.iter().enumerate() { let sg = if m == Mode::Mirror && i >= half { -1.0 } else { 1.0 }; let j = i % half; r[2 * j] += sg * g[s][0] / AN; r[2 * j + 1] += g[s][1]; } r }
/// Lowers a curve's scale. A refused step leaves its slopes behind as cuts, so contacts that only appear nearby are seen (the library's worsen stalls there).
fn worse(s: &Shape, k: &[P], iters: usize, rho0: f64, window: f64) -> (f64, Vec<P>, f64) {
    let mut k = unit(k); let mut rho = rho0; let (mut f, mut g) = curve_slopes(s, &k, GRID, window); if f.is_empty() { return (f64::MAX, k, rho); } let mut hist: Vec<(f64, Vec<f64>)> = vec![]; let ip = |a: &[f64], b: &[f64]| a.iter().zip(b).map(|(x, y)| x * y).sum::<f64>();
    for _ in 0..iters { let mut fs = f.clone(); let mut gs = g.clone(); for h in &hist { fs.push(h.0.min(f[0])); gs.push(h.1.clone()); } let (d, drop, _) = minmax_step(&fs, &gs, rho); if drop < 1e-11 || rho < 1e-10 { break; }
        let c = unit(&k.iter().enumerate().map(|(i, v)| [v[0] + d[2 * i], v[1] + d[2 * i + 1]]).collect::<Vec<_>>()); let (nf, ng) = curve_slopes(s, &c, GRID, window); if nf.is_empty() || !nf[0].is_finite() { rho *= 0.35; continue; }
        if f[0] - nf[0] > 0.1 * drop { if f[0] - nf[0] > 0.6 * drop { rho *= 2.5; } k = c; f = nf; g = ng; hist.clear(); }
        else { for (a, b) in nf.iter().zip(&ng) { let t = a - ip(b, &d); if t > f[0] - 3.0 * drop { hist.push((t, b.clone())); } } let l = hist.len(); if l > 40 { hist.drain(0..l - 40); } rho *= 0.6; } }
    (f[0], k, rho)
}
/// Rounded polygons: a mix of a segment, rectangle, triangle, regular or random polygon with a disc.
fn rounded(g: &mut Rng) -> Vec<P> { let base = match g.next() % 5 { 0 => segment(), 1 => rect(0.05 + 0.2 * g.f()), 2 => random_curve(3, g), 3 => regular(3 + (g.next() % 4) as usize), _ => random_curve(4 + (g.next() % 3) as usize, g) };
    let t = 0.75 * g.f(); let n = 2 + (g.next() % 3) as usize; let c = regular(n * base.len().max(3)); let mut v = vec![]; for a in &base { for b in &c { v.push([(1.0 - t) * a[0] + t * b[0] + 1e-9 * g.f(), (1.0 - t) * a[1] + t * b[1] + 1e-9 * g.f()]); } } tidy(&v) }
fn crit(x: &[f64], s: &Shape, o: &[usize], m: Mode, k: &[P], iters: usize, rho: f64) -> Crit {
    let (lam, k, r) = worse(s, k, iters, rho.clamp(1e-5, 0.02), 0.03); let ps = peaks(s, &k, GRID, 0.03); let (f, g) = curve_slopes(s, &k, GRID, 0.03);
    let (_, _, w) = if f.is_empty() { (vec![], 0.0, vec![]) } else { minmax_step(&f, &g, 1e-4) }; let a = s.area(); let l = lam; let mut v: Vec<P> = s.area_slopes().iter().map(|d| [d[0] / (l * l), d[1] / (l * l)]).collect(); let z = -2.0 * a / (l * l * l);
    for (p, wp) in ps.iter().zip(&w) { if *wp == 0.0 { continue; } for (u, q) in &p.parts { let pts = place(&k, q.th, q.flip); for i in 0..3 { let e = q.e[i]; let n = s.n[e]; let c = pts[q.v[i]]; let c = [p.lam * c[0] + q.t[0], p.lam * c[1] + q.t[1]];
        let y = -n[1] * c[0] + n[0] * c[1]; v[e][0] -= z * wp * u * q.mu[i] * y; v[e][1] += z * wp * u * q.mu[i]; } } }
    Crit { ties: f.iter().filter(|&&y| y > f[0] - 1e-6).count(), k, rho: r, lam, up: a / (l * l), g: reduce(&v, o, m, x.len()) }
}
fn par<T: Send, F: Fn(usize) -> T + Sync>(n: usize, f: F) -> Vec<T> { let next = std::sync::atomic::AtomicUsize::new(0); let all = std::sync::Mutex::new(vec![]);
    std::thread::scope(|sc| for _ in 0..threads() { sc.spawn(|| loop { let i = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed); if i >= n { break; } let r = f(i); all.lock().unwrap().push((i, r)); }); });
    let mut v = all.into_inner().unwrap(); v.sort_by_key(|p| p.0); v.into_iter().map(|p| p.1).collect() }
fn eval(x: &[f64], m: Mode, ks: &[Crit], iters: usize) -> Vec<Crit> { let (s, o) = shape(x, m); par(ks.len(), |i| crit(x, &s, &o, m, &ks[i].k, iters, ks[i].rho)) }
fn top(c: &[Crit]) -> f64 { c.iter().map(|k| k.up).fold(f64::MIN, f64::max) }
fn valid(s: &Shape) -> bool { let c = s.corners(); s.c.iter().all(|&c| c > 0.0) && c.len() >= 3 && c.iter().all(|q| q.1 != usize::MAX) && s.area() > 0.05 && s.area() < 0.5 }
/// Numbers that do not change under shift, turn, flip: area, diameter, width, perimeter moments.
fn marks(k: &[P]) -> [f64; 5] { let n = k.len(); let mut m = [0.0; 5]; let (mut c, mut q) = ([0.0; 2], [0.0; 3]); let l = length(k);
    for i in 0..n { let (a, b) = (k[i], k[(i + 1) % n]); let w = norm(sub(b, a)) / l; for t in 0..2 { c[t] += w * (a[t] + b[t]) / 2.0; } let f = |u: usize, v: usize| w * (2.0 * a[u] * a[v] + 2.0 * b[u] * b[v] + a[u] * b[v] + a[v] * b[u]) / 6.0; q[0] += f(0, 0); q[1] += f(0, 1); q[2] += f(1, 1); for j in 0..n { m[1] = f64::max(m[1], norm(sub(a, k[j]))); } }
    let (a, b, d) = (q[0] - c[0] * c[0], q[1] - c[0] * c[1], q[2] - c[1] * c[1]); m[0] = area(k).abs(); m[2] = a + d; m[3] = (a * d - b * b).max(0.0).sqrt();
    m[4] = (0..n).filter(|&i| norm(sub(k[(i + 1) % n], k[i])) > 1e-9).map(|i| { let (a, b) = (k[i], k[(i + 1) % n]); let e = sub(b, a); k.iter().map(|&p| cross(e, sub(p, a)).abs() / norm(e)).fold(0.0, f64::max) }).fold(f64::MAX, f64::min); if n < 3 { m[4] = 0.0; } m }
fn same(a: &[P], b: &[P], tol: f64) -> bool { let (p, q) = (marks(a), marks(b)); (0..5).all(|i| (p[i] - q[i]).abs() < tol) }
fn split(k: &[P], g: &mut Rng, e: f64) -> Vec<P> { let n = k.len(); (0..n).flat_map(|i| { let (a, b) = (k[i], k[(i + 1) % n]); [a, [(a[0] + b[0]) / 2.0, (a[1] + b[1]) / 2.0]] }).map(|p| [p[0] + e * g.gauss(), p[1] + e * g.gauss()]).collect() }
/// Hull without corners whose removal costs less than 1e-6 of length (it changes a scale by no more than about that).
fn trim(k: &[P]) -> Vec<P> { let mut v = tidy(k); loop { let n = v.len(); if n < 5 { break; } let c = |i: usize| { let (a, b, c) = (v[(i + n - 1) % n], v[i], v[(i + 1) % n]); norm(sub(b, a)) + norm(sub(c, b)) - norm(sub(c, a)) }; let i = (0..n).min_by(|&a, &b| c(a).partial_cmp(&c(b)).unwrap()).unwrap(); if c(i) > if n > 30 { 3e-6 } else { 1e-6 } { break; } v.remove(i); } unit(&v) }
/// The standing warm starts of every search: cut squares and rectangles over side and cut, near-rectangles with 1, 2 or 4 cut corners, regular 5- to 12-gons.
fn standing() -> Vec<Vec<P>> { let cutr = |w: f64, h: f64, c: [f64; 4]| { let q = [[0.0, 0.0], [w, 0.0], [w, h], [0.0, h]]; let mut v = vec![]; for i in 0..4 { let u = |b: P| { let d = sub(b, q[i]); let n = norm(d); [q[i][0] + c[i] * d[0] / n, q[i][1] + c[i] * d[1] / n] }; if c[i] == 0.0 { v.push(q[i]); } else { v.push(u(q[(i + 3) % 4])); v.push(u(q[(i + 1) % 4])); } } unit(&v) };
    let mut v = vec![unit(&{ let h = 0.1 + 0.05 / 2f64.sqrt(); vec![[-0.1, -h], [0.1, -h], [h, -0.1], [h, 0.1], [0.1, h], [-0.1, h], [-h, 0.1], [-h, -0.1]] })];
    for asp in [1.0, 0.88, 0.75, 0.6, 0.45, 0.3] { for c in [0.1, 0.2, 0.32] { v.push(cutr(0.25, 0.25 * asp, [c * 0.25 * asp; 4])); } }
    for c in [0.02, 0.05] { for m in [[1, 0, 0, 0], [1, 0, 1, 0], [0, 1, 0, 1], [1, 1, 0, 0], [0, 1, 1, 0], [1, 1, 1, 1]] { v.push(cutr(0.23, 0.26, m.map(|b| b as f64 * c))); } }
    v.extend((5..13).map(regular)); v }
/// Searches: the pool, the pool with extra corners and a shake, simple curves, random curves. Worst first, no two alike.
fn search(s: &Shape, pool: &[Crit], fresh: usize, iters: usize, seed: u64) -> Vec<(f64, Vec<P>, f64)> {
    let sd = standing(); let ns = sd.len(); let np = pool.len(); let mut v = par(2 * np + 6 + fresh + ns, |i| { let mut g = Rng(seed.wrapping_mul(7919).wrapping_add(i as u64 * 104729));
        let k = if i >= 2 * np + 6 + fresh { sd[i - 2 * np - 6 - fresh].clone() } else if i < np { pool[i].k.clone() } else if i < 2 * np { let e = 0.01 * g.f() * g.f(); if pool[i - np].k.len() > 24 { split(&pool[i - np].k, &mut g, e).into_iter().step_by(2).collect() } else { split(&pool[i - np].k, &mut g, e) } } else if i < 2 * np + 6 { match i - 2 * np { 0 => segment(), 1 => regular(3), 2 => regular(12), 3 => regular(24), 4 => rect(0.17), _ => split(&segment(), &mut g, 0.01) } } else if i % 2 == 0 { rounded(&mut g) } else { random_curve(3 + (g.next() % 10) as usize, &mut g) };
        let (l, k, r) = worse(s, &k, iters, if i < np { 1e-3 } else { 0.02 }, 0.04); let q = trim(&k); let lq = scale(s, &q, GRID); if lq < l + 2e-6 { (lq, q, r) } else { (l, tidy(&k), r) } });
    v.retain(|x| x.0.is_finite() && x.0 > 0.1); v.sort_by(|a, b| a.0.partial_cmp(&b.0).unwrap()); let mut o: Vec<(f64, Vec<P>, f64)> = vec![]; let lim = v[0].0 * 1.006;
    for x in v { if x.0 < lim && o.len() < 50 && o.iter().all(|y| !same(&x.1, &y.1, 1.5e-3)) { o.push(x); } } o
}
fn from_points(p: &[P]) -> Vec<f64> { let s = Shape::of_points(p); s.phi.iter().zip(&s.c).flat_map(|(a, b)| [a * AN, *b]).collect() }
fn normal(x: &mut Vec<f64>, l: f64) { for i in (1..x.len()).step_by(2) { x[i] /= l; } }
fn parse(l: &str) -> Vec<P> { l.split_whitespace().filter(|t| t.contains(',')).map(|t| { let q: Vec<f64> = t.split(',').map(|v| v.parse().unwrap()).collect(); [q[0], q[1]] }).collect() }
/// Cuts one more corner: each corner and three depths, the least top over the pool wins.
fn cut(x: &[f64], m: Mode, pool: &[Crit]) -> Vec<f64> { let (s, _) = shape(x, m); let c = s.points(); let n = c.len(); let mut best = (f64::MAX, x.to_vec());
    for i in 0..n { let (p, q, r) = (c[(i + n - 1) % n], c[i], c[(i + 1) % n]); let u = |a: P| { let l = norm(a); [a[0] / l, a[1] / l] }; let (a, b) = (u([q[1] - p[1], p[0] - q[0]]), u([r[1] - q[1], q[0] - r[0]])); let w = u([a[0] + b[0], a[1] + b[1]]);
        for d in [0.0003, 0.001, 0.003] { let mut y = x.to_vec(); y.extend([w[1].atan2(w[0]) * AN, dot(w, q) - d]); if !valid(&shape(&y, m).0) { continue; } let t = if pool.is_empty() { shape(&y, m).0.area() } else { top(&eval(&y, m, pool, 6)) }; if t < best.0 { best = (t, y); } } }
    best.1 }
/// Drops the half plane whose loss adds least area.
fn drop_edge(x: &[f64], m: Mode) -> Vec<f64> { (0..x.len() / 2).map(|i| { let mut y = x.to_vec(); y.drain(2 * i..2 * i + 2); let s = shape(&y, m).0; (if valid(&s) { s.area() } else { 9.0 }, y) }).min_by(|a, b| a.0.partial_cmp(&b.0).unwrap()).unwrap().1 }

fn describe(x: &[f64], m: Mode, pool: &[Crit]) { let (s, _) = shape(x, m); let lo = pool.iter().map(|c| c.lam).fold(f64::MAX, f64::min);
    let mut v: Vec<&Crit> = pool.iter().filter(|c| c.lam < lo + 2e-3).collect(); v.sort_by(|a, b| a.lam.partial_cmp(&b.lam).unwrap());
    for c in v { let k = tidy(&c.k); let n = k.len(); let sd: Vec<String> = (0..n).map(|i| format!("{:.5}", norm(sub(k[(i + 1) % n], k[i])))).collect(); let an: Vec<String> = (0..n).map(|i| { let (a, b) = (sub(k[i], k[(i + n - 1) % n]), sub(k[(i + 1) % n], k[i])); format!("{:.1}", 180.0 - cross(a, b).atan2(dot(a, b)).to_degrees()) }).collect(); let mk = marks(&k);
        let ps = peaks(&s, &c.k, GRID, 1e-3); let near = |t: f64| ps.iter().filter(|p| p.lam > ps[0].lam - t).count();
        println!("  crit {:+.2e} corners {n} sides {} angles {} area {:.5} diam {:.5} width {:.5} placements tied 1e-6:{} 1e-5:{} 1e-4:{}", c.lam / lo - 1.0, sd.join(" "), an.join(" "), mk[0], mk[1], mk[4], near(1e-6), near(1e-5), near(1e-4)); } }

fn main() {
    let a: Vec<String> = std::env::args().collect(); let t0 = std::time::Instant::now(); let before = std::cell::Cell::new(0.0); let el = || before.get() + t0.elapsed().as_secs_f64();
    if a[1] == "trace" { let it: usize = a[2].parse().unwrap(); for l in std::fs::read_to_string(&a[3]).unwrap().lines() { let s = Shape::of_points(&parse(l)); println!("{}", &l[..20]);
        for kind in 0..4 { let t = el(); let v = par(100, |i| { let mut g = Rng(i as u64 * 977 + 5); let k = match kind { 0 => random_curve(6, &mut g), 1 => random_curve(12, &mut g), 2 => rounded(&mut g), _ => split(&rounded(&mut g), &mut g, 1e-3) }; (worse(&s, &k, it, 0.02, 0.04).0, worsen(&s, &k, it, GRID).0, k.len()) }); let t = el() - t; let mut a: Vec<f64> = v.iter().map(|x| x.0).collect(); let mut b: Vec<f64> = v.iter().map(|x| x.1).collect(); a.sort_by(|x, y| x.partial_cmp(y).unwrap()); b.sort_by(|x, y| x.partial_cmp(y).unwrap());
            println!(" kind {kind} {t:.1}s mine {:.6} {:.6} {:.6} {:.6} {:.6}; library {:.6} {:.6} {:.6} {:.6} {:.6}", a[0], a[1], a[5], a[20], a[50], b[0], b[1], b[5], b[20], b[50]); } } return; }
    if a[1] == "check2" { // check2 <seed> <starts> <pool> <file>: all starts 30 iterations, then the 600 best of them, the pool and the standing starts 200 more
        let seed: u64 = a[2].parse().unwrap(); let n: usize = a[3].parse().unwrap(); let q: Vec<Vec<P>> = std::fs::read_to_string(&a[4]).unwrap().lines().map(parse).collect();
        for l in std::fs::read_to_string(&a[5]).unwrap().lines().filter(|l| !l.trim().is_empty()) { let p = parse(l); let s = Shape::of_points(&p); let t = el();
            let mut v = par(n, |i| { let mut g = Rng(seed.wrapping_mul(7919).wrapping_add(i as u64 * 104729)); let k = if i % 2 == 0 { rounded(&mut g) } else { random_curve(3 + (g.next() % 10) as usize, &mut g) }; worse(&s, &k, 30, 0.02, 0.04) }); v.retain(|x| x.0.is_finite() && x.0 > 0.1); v.sort_by(|a, b| a.0.partial_cmp(&b.0).unwrap()); v.truncate(600); let nv = v.len();
            let mut st: Vec<Vec<P>> = v.into_iter().map(|x| x.1).collect(); st.extend(standing()); let ne = st.len(); st.extend(q.iter().cloned()); let mut w: Vec<(usize, f64, Vec<P>)> = par(st.len(), |i| { let r = worse(&s, &st[i], 200, 0.005, 0.04); (i, r.0, tidy(&r.1)) }); w.retain(|x| x.1.is_finite() && x.1 > 0.1);
            let u = |lo: usize, hi: usize| w.iter().filter(|x| x.0 >= lo && x.0 < hi).map(|x| s.area() / (x.1 * x.1)).fold(0.0, f64::max); println!("CHECK2 {} seed {seed} edges {} U fresh {:.9} standing {:.9} pool {:.9} ALL {:.9} ({:.0}s)", l.split_whitespace().next().unwrap(), s.n.len(), u(0, nv), u(nv, ne), u(ne, st.len()), u(0, st.len()), el() - t);
            w.sort_by(|a, b| a.1.partial_cmp(&b.1).unwrap()); println!("  fresh starts within 1e-5 of the worst: {}", w.iter().filter(|x| x.0 < nv && x.1 < w[0].1 * (1.0 + 1e-5)).count()); let mut o: Vec<Crit> = vec![]; for x in &w { if x.1 < w[0].1 * 1.002 && o.iter().all(|y| !same(&y.k, &x.2, 1.5e-3)) { o.push(Crit { k: x.2.clone(), rho: 1e-3, lam: x.1, up: 0.0, g: vec![], ties: 0 }); } } describe(&from_points(&p), Mode::None, &o);
            std::fs::write(format!("{}.{}.{seed}.crit", a[5], l.split_whitespace().next().unwrap()), o.iter().map(|c| c.k.iter().map(|p| format!("{:.10},{:.10}", p[0], p[1])).collect::<Vec<_>>().join(" ") + "\n").collect::<String>()).unwrap(); } return; }
    if a[1] == "check" { // check <seed> <starts> <iters> <file>: final check of every line of the file, or of the last one with "last"
        let seed: u64 = a[2].parse().unwrap(); let (n, it): (usize, usize) = (a[3].parse().unwrap(), a[4].parse().unwrap()); let txt = std::fs::read_to_string(&a[5]).unwrap();
        for l in txt.lines().filter(|l| !l.trim().is_empty()) { let p = parse(l); let s = Shape::of_points(&p); let mut v = search(&s, &[], n, it, seed); let alone = s.area() / v[0].0.powi(2); if let Some(f) = a.get(6) { let q: Vec<Crit> = std::fs::read_to_string(f).unwrap().lines().map(|l| Crit { k: parse(l), rho: 1e-3, lam: 1.0, up: 0.0, g: vec![], ties: 0 }).collect(); v.extend(search(&s, &q, 0, it, seed)); v.sort_by(|a, b| a.0.partial_cmp(&b.0).unwrap()); let mut o: Vec<(f64, Vec<P>, f64)> = vec![]; for x in v { if o.iter().all(|y| !same(&x.1, &y.1, 1.5e-3)) { o.push(x); } } v = o; } print!("without pool {alone:.9} "); let z = v[0].0; println!("CHECK {} edges {} area {:.8} scale {:.8} U {:.8} ({:.0}s)", l.split_whitespace().take(3).collect::<Vec<_>>().join(" "), s.n.len(), s.area(), z, s.area() / (z * z), el());
            if a.len() > 6 { let x = from_points(&p); let c: Vec<Crit> = v.iter().map(|k| Crit { k: k.1.clone(), rho: 1e-3, lam: k.0, up: 0.0, g: vec![], ties: 0 }).collect(); describe(&x, Mode::None, &c); } }
        return; }
    let secs: f64 = a[1].parse().unwrap(); let seed: u64 = a[2].parse().unwrap(); let edges: usize = a[3].parse().unwrap(); let m = match a[4].as_str() { "central" => Mode::Central, "mirror" => Mode::Mirror, _ => Mode::None }; let mut g = Rng(seed * 31 + 7);
    let vars = if m == Mode::None { edges } else { edges / 2 };
    let mut x: Vec<f64> = if a[5] == "rand" { loop { let span = if m == Mode::None { 2.0 * PI } else { PI }; let (lx, ly) = (0.17 + 0.05 * g.f(), 0.14 + 0.03 * g.f()); let tilt = if m == Mode::Mirror { 0.0 } else { g.f() };
            let x: Vec<f64> = (0..vars).flat_map(|i| { let p = span * (i as f64 + 0.15 + 0.7 * g.f()) / vars as f64; let (sn, c) = (p + tilt).sin_cos(); let (u, v) = ((lx * c).abs() + (ly * sn).abs(), ((lx * c).powi(2) + (ly * sn).powi(2)).sqrt()); [p * AN, (0.4 * u + 0.6 * v) * (1.0 + 0.05 * g.gauss())] }).collect();
            let s = shape(&x, m).0; if valid(&s) && s.corners().len() == s.n.len() { break x; } } }
        else { let p: Vec<P> = if a[5] == "hex" { let r = std::f64::consts::FRAC_1_PI; let l = (0.25 - r * r).sqrt(); let (s, t, s2) = (0.1420171, 0.1481552, 0.0617141); let t2 = t / s * s2; vec![[s, 0.0], [l, 0.0], [l, r - t2], [l - s2, r], [0.0, r], [0.0, t]] }
            else if let Some(f) = a[5].strip_prefix("file:") { parse(std::fs::read_to_string(f).unwrap().lines().filter(|l| !l.trim().is_empty()).last().unwrap()) } else { parse(&a[5]) }; from_points(&p) };
    // At the centre x the pool is kept for good: curves found at a refused trial join it as they are. A trial counts only after a search at the trial.
    let seedn = std::cell::Cell::new(seed * 100000); let look = |x: &mut Vec<f64>, pool: &[Crit], fresh: usize, iters: usize| -> (f64, Vec<Crit>) { seedn.set(seedn.get() + 1); let s = shape(x, m).0; let v = search(&s, pool, fresh, iters, seedn.get()); normal(x, v[0].0); let (s, o) = shape(x, m);
        let mut p = par(v.len(), |i| crit(x, &s, &o, m, &v[i].1, 2, v[i].2)); let lo = p.iter().map(|c| c.lam).fold(f64::MAX, f64::min); normal(x, lo); for c in p.iter_mut() { c.lam /= lo; for q in (1..c.g.len()).step_by(2) { c.g[q] *= lo; } } (top(&p), p) };
    let join = |x: &[f64], pool: &mut Vec<Crit>, new: &[Crit], most: usize| { let (s, o) = shape(x, m); let add: Vec<&Crit> = new.iter().take(most).filter(|c| pool.iter().all(|q| !same(&q.k, &c.k, 3e-4))).collect(); let v = par(add.len(), |i| crit(x, &s, &o, m, &add[i].k, 0, 1e-3)); pool.extend(v); pool.sort_by(|a, b| b.up.partial_cmp(&a.up).unwrap()); pool.truncate(45); };
    if m == Mode::None { while x.len() / 2 > vars { x = drop_edge(&x, m); } }
    let old: Vec<Crit> = std::env::var("POOL").ok().and_then(|f| std::fs::read_to_string(f).ok()).map_or(vec![], |t| t.lines().map(|l| Crit { k: parse(l), rho: 1e-3, lam: 1.0, up: 0.0, g: vec![], ties: 0 }).collect()); let sv = Save::new(&["NOFLIP", "POOL", "FIN"]); let saved = sv.read(); let (mut f, mut pool) = if saved.is_some() { (0.0, vec![]) } else { look(&mut x, &old, 60, 60) }; while saved.is_none() && x.len() / 2 < vars { x = cut(&x, m, &pool); let r = look(&mut x, &pool, 20, 40); f = r.0; pool = r.1; }
    let mut box_ = 0.01; let mut rho = 1e-3; let (mut steps, mut rounds, mut fails, mut good) = (0, 0, 0, 0); let mut done: Option<(f64, f64)> = None;
    if let Some(r) = saved { let h = &r[0]; rounds = h[0] as usize; steps = h[1] as usize; good = h[2] as usize; fails = h[3] as usize; f = h[4]; box_ = h[5]; rho = h[6]; seedn.set(h[7] as u64); before.set(h[8]); if h[9] > 0.0 { done = Some((h[10], h[11])); } x = r[1].clone();
        pool = r[2..].chunks(2).map(|c| Crit { rho: c[0][0], lam: c[0][1], up: c[0][2], ties: c[0][3] as usize, g: c[0][4..].to_vec(), k: pairs(&c[1]) }).collect(); }
    println!("start {f:.8} edges {} pool {} {:.1}s", shape(&x, m).0.n.len(), pool.len(), el());
    while el() < secs { let mut r = vec![vec![rounds as f64, steps as f64, good as f64, fails as f64, f, box_, rho, seedn.get() as f64, el(), done.is_some() as u8 as f64, done.map_or(0.0, |d| d.0), done.map_or(0.0, |d| d.1)], x.clone()];
        for c in &pool { let mut v = vec![c.rho, c.lam, c.up, c.ties as f64]; v.extend(&c.g); r.push(v); r.push(flat(&c.k)); } sv.write(&r); rounds += 1; let mut hist: Vec<(f64, Vec<f64>)> = vec![]; let (mut y, mut pl, mut fy) = (x.clone(), pool.clone(), f); let mut nice = 0;
        for _ in 0..14 { let mut fs: Vec<f64> = pl.iter().map(|c| c.up).collect(); let mut gs: Vec<Vec<f64>> = pl.iter().map(|c| c.g.clone()).collect(); for h in &hist { fs.push(h.0.min(fy)); gs.push(h.1.clone()); }
            let (mut d, mut drop, _) = minmax_step(&fs, &gs, rho); if drop < 1e-10 || rho < 1e-10 || nice > 4 { break; }
            let far = y.iter().zip(&d).zip(&x).map(|((a, b), c)| (a + b - c).abs()).fold(0.0, f64::max); if far > box_ { if nice > 0 { break; } let t = box_ / far; d.iter_mut().for_each(|v| *v *= t); drop *= t; }
            let z: Vec<f64> = y.iter().zip(&d).map(|(a, b)| a + b).collect(); if !valid(&shape(&z, m).0) { rho *= 0.3; continue; }
            let np = eval(&z, m, &pl, 10); let nf = top(&np); steps += 1; let ip = |c: &[f64]| c.iter().zip(&d).map(|(a, b)| a * b).sum::<f64>();
            if fy - nf > 0.1 * drop { if fy - nf > 0.6 * drop { rho *= 2.0; } for h in hist.iter_mut() { h.0 += ip(&h.1); } for c in &pl { hist.push((c.up + ip(&c.g), c.g.clone())); } hist.retain(|h| h.0 > nf - 0.0003); y = z; pl = np; fy = nf; nice += 1; }
            else { for c in &np { let t = c.up - ip(&c.g); if t > fy - 0.0005 { hist.push((t, c.g.clone())); } } rho *= 0.5; } let l = hist.len(); if l > 80 { hist.drain(0..l - 80); } }
        rho = rho.clamp(1e-7, 1.0); let mut t = y.clone(); let (ft, found) = look(&mut t, &pl, 40, 50);
        if ft < f - 1e-9 { if f - ft > 0.3 * (f - fy) { box_ = (box_ * 1.6f64).min(0.02); } let old = std::mem::take(&mut pool); x = t; f = ft; pool = found; join(&x, &mut pool, &pl, 60); let _ = old; good += 1; fails = 0; }
        else { join(&x, &mut pool, &found, 12); f = top(&pool); box_ *= 0.5; fails += 1; if rho > box_ { rho *= 0.5; } }
        if rounds % 15 == 1 { println!("{rounds:4} {:4.0}s steps {steps} good {good} pool {} active(1e-6) {} box {box_:.1e} rho {rho:.1e} f {f:.8} model {fy:.8} trial {ft:.8}", el(), pool.len(), pool.iter().filter(|c| c.up > f - 1e-6).count()); }
        if fails >= 5 || box_ < 1e-6 { let mut t = x.clone(); let (ft, found) = look(&mut t, &pool, 250, 80); println!("{rounds:4} {:4.0}s STRONG {f:.8} -> {ft:.8} box {box_:.1e}", el()); let was = f; x = t; f = ft; let old = std::mem::replace(&mut pool, found); join(&x, &mut pool, &old, 60); f = f.max(top(&pool)); done = Some((was, f)); if f - was < 1e-7 && box_ < 1e-6 { break; } box_ = f64::max(box_ * 8.0, 1e-4); rho = rho.max(1e-4); fails = 0; } }
    // final: two fresh seeds on the end shape, with the pool
    let mut us = vec![]; for q in 0..2 { let fin: usize = std::env::var("FIN").ok().and_then(|v| v.parse().ok()).unwrap_or(200); let (s, _) = shape(&x, m); let v = search(&s, &pool, fin, 100, seed * 7 + 900001 + q); us.push(s.area() / v[0].0.powi(2)); let (s, o) = shape(&x, m); for w in &v { if pool.iter().all(|c| !same(&c.k, &w.1, 1e-4)) { pool.push(crit(&x, &s, &o, m, &w.1, 3, w.2)); } } }
    let u = us[0].max(us[1]); let (s, _) = shape(&x, m); let z = (s.area() / u).sqrt(); println!("FINAL edges {} mode {} start {} seed {seed} U {u:.9} seeds {:.9} {:.9} live corners {} steps {steps} {:.0}s (loop best strong {:?})", s.n.len(), a[4], &a[5][..a[5].len().min(40)], us[0], us[1], Shape::of_points(&s.points()).n.len(), el(), done);
    let line = format!("pool{}-{}-s{seed} {u:.9} edges {} {}\n", edges, a[4], s.n.len(), s.points().iter().map(|p| format!("{:.10},{:.10}", p[0] / z, p[1] / z)).collect::<Vec<_>>().join(" ")); print!("SHAPE {line}"); pool.sort_by(|a, b| a.lam.partial_cmp(&b.lam).unwrap()); std::fs::write(format!("{}.pool{}-{}-s{seed}", a[6], edges, a[4]), pool.iter().take(80).map(|c| c.k.iter().map(|p| format!("{:.10},{:.10}", p[0], p[1])).collect::<Vec<_>>().join(" ") + "\n").collect::<String>()).unwrap(); std::fs::OpenOptions::new().create(true).append(true).open(&a[6]).unwrap().write_all(line.as_bytes()).unwrap(); normal(&mut x, z); for c in pool.iter_mut() { c.lam /= z; } describe(&x, m, &pool); sv.done();
}
