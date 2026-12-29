//! tune <secs> <seed> <shape..>: raises the least hull area by changing the shapes. r:W has one parameter, m:x,y,.. all but its first x.
//! The value is an upper estimate: the inner search only finds placements.
use bounds::*;
type Z = [f64; NV];
fn gauss(g: &mut Rng) -> f64 { (-2.0 * (1.0 - g.f()).ln()).sqrt() * (6.283185307179586 * g.f()).cos() }
fn descend(p: &Problem, mut x: Z, mut s: f64, iters: usize, g: &mut Rng, ids: &mut Vec<Id>, stop: f64) -> (f64, Z) {
    let mut f = p.quick(&x, ids);
    for _ in 0..iters { if s < 1e-7 || f < stop { break; }
        let mut y = x; let one = g.f(); let small = if g.f() < 0.5 { 1.0 } else { 0.1 };
        if one < 0.25 { let i = (g.next() % p.dim as u64) as usize; y[i] += s * gauss(g) * if is_angle(i) { 2.0 } else { 0.5 }; }
        else { for i in 0..p.dim { y[i] += small * s * gauss(g) * if is_angle(i) { 1.0 } else { 0.2 }; } }
        let v = p.quick(&y, ids); if v < f { f = v; x = y; s *= 1.4; } else { s *= 0.985; } }
    (f, x)
}
fn random(p: &Problem, g: &mut Rng) -> Z { let mut z = [0.0; NV]; for i in 0..p.dim { z[i] = if is_angle(i) { 6.283 * g.f() } else { 0.16 * g.f() - 0.08 }; } z }
/// Least area found: from the pool first, stopping early once below `stop`; then `fresh` random starts, which join the pool.
fn least(p: &Problem, pool: &mut Vec<(f64, Z)>, fresh: usize, stop: f64, g: &mut Rng) -> f64 {
    let mut ids = vec![]; let mut best = 9.0f64;
    for e in pool.iter_mut() { let r = descend(p, e.1, 0.01, 2500, g, &mut ids, stop); *e = r; best = best.min(r.0); if best < stop { break; } }
    if best >= stop { for _ in 0..fresh { let r = descend(p, random(p, g), 0.2, 9000, g, &mut ids, stop); best = best.min(r.0); pool.push(r); if best < stop { break; } } }
    pool.sort_by(|a, b| a.0.partial_cmp(&b.0).unwrap()); pool.truncate(24); best
}
fn main() {
    let a: Vec<String> = std::env::args().collect(); let secs: f64 = a[1].parse().unwrap(); let mut g = Rng(a[2].parse::<u64>().unwrap() * 1009);
    let mut q: Vec<(char, Vec<f64>)> = a[3..].iter().map(|s| (s.chars().next().unwrap(), s[2..].split(',').map(|x| x.parse().unwrap()).collect())).collect();
    let text = |q: &Vec<(char, Vec<f64>)>| q.iter().map(|(c, v)| format!("{c}:{}", v.iter().map(|x| format!("{x:.4}")).collect::<Vec<_>>().join(","))).collect::<Vec<_>>();
    let make = |q: &Vec<(char, Vec<f64>)>| { let t = text(q); let s: Vec<_> = t.iter().map(|s| shape(s)).collect(); if s.iter().any(|v| v.len() < 3) { None } else { Some(Problem::new(&s)) } };
    let t = std::time::Instant::now(); let mut pool = vec![]; let mut best = least(&make(&q).unwrap(), &mut pool, 40, 0.0, &mut g); let first = best;
    let (mut s, mut n, mut hits) = (0.06, 0, 0);
    while t.elapsed().as_secs_f64() < secs { n += 1;
        let mut c = q.clone(); let all = g.f() < 0.6; let pick = g.next() as usize % c.len();
        for (k, (ch, v)) in c.iter_mut().enumerate() { if !all && k != pick { continue; } for (i, x) in v.iter_mut().enumerate() {
            if *ch == 'r' { *x = (*x + 0.4 * s * gauss(&mut g)).clamp(0.005, 0.25); } else if i > 0 { *x = (*x + 2.0 * s * gauss(&mut g)).max(0.0); } } }
        let Some(p) = make(&c) else { continue }; let mut pc = pool.clone();
        let v = least(&p, &mut pc, 8, best, &mut g);
        if v > best + 1e-7 { let v = least(&p, &mut pc, 16, best, &mut g); if v > best { best = v; q = c; pool = pc; hits += 1; s = (s * 1.5f64).min(0.15); continue; }
        }
        // the current shapes' own value is only an upper estimate: keep lowering it with what the trials found
        if n % 10 == 0 { let p = make(&q).unwrap(); best = best.min(least(&p, &mut pool, 2, 0.0, &mut g)); }
        s = (s * 0.97f64).max(0.0015);
    }
    let p = make(&q).unwrap(); let v = least(&p, &mut pool, 60, 0.0, &mut g).min(best);
    println!("{v:.6} (from {first:.6}, {n} tried, {hits} better) {}", text(&q).join(" "));
}
