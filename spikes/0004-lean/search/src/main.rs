//! search <A> <half-side a in units> [out]: disc, segment and one rectangle, angle as u = tan(θ/2). Not trusted: floating point.
//! Lengths and u are in units of 1/L. Writes the certificate as text, one box to a line.
use std::f64::consts::PI;
use std::fmt::Write;
const L: f64 = 1048576.0;
const ND: usize = 96;
type P = (f64, f64);
type Id = (u8, u8); // body (0 disc, 1 segment, 2 rectangle), vertex
type Poly = [[f64; 6]; 3]; // power of u; then 1, x1, y1, x2, y2, t1 × t2
fn cross(a: P, b: P) -> f64 { a.0 * b.1 - a.1 * b.0 }
fn sub(a: P, b: P) -> P { (a.0 - b.0, a.1 - b.1) }
fn j(a: P) -> P { (-a.1, a.0) }
#[derive(Clone, Copy)]
struct Bx { c: [f64; 5], h: [f64; 5] }
struct Pb { disc: Vec<P>, rect: [P; 4], a2: f64, floor: f64, reach: f64, nd: usize }

/// Adds s·(t_b × o) to row `r`, b = 1 or 2.
fn txo(r: &mut [f64; 6], b: usize, o: P, s: f64) { r[2 * b - 1] += s * o.1; r[2 * b] -= s * o.0; }
impl Pb {
    fn off(&self, i: Id) -> (P, f64) { if i.0 == 0 { (self.disc[i.1 as usize], 0.0) } else { ((if i.1 == 0 { 0.25 } else { -0.25 }, 0.0), 1.0) } }
    /// (1 + u²) times the cross product of two followed points.
    fn edge(&self, p: Id, q: Id) -> Poly {
        let mut m = [[0.0; 6]; 3];
        if p.0 == 2 && q.0 == 2 {
            let (v, w) = (self.rect[p.1 as usize], self.rect[q.1 as usize]); let d = sub(w, v);
            m[0][0] = cross(v, w); m[2][0] = m[0][0]; txo(&mut m[0], 2, d, 1.0); txo(&mut m[2], 2, d, -1.0); txo(&mut m[1], 2, j(d), 2.0); return m;
        }
        if p.0 != 2 && q.0 != 2 {
            let ((o, s), (e, t)) = (self.off(p), self.off(q));
            for k in [0, 2] { m[k][0] = cross(o, e); txo(&mut m[k], 1, o, -t); txo(&mut m[k], 1, e, s); } return m;
        }
        let (r, x, g) = if p.0 == 2 { (p, q, 1.0) } else { (q, p, -1.0) };
        let v = self.rect[r.1 as usize]; let (o, s) = self.off(x);
        for (k, v, f) in [(0, v, g), (1, j(v), 2.0 * g), (2, (-v.0, -v.1), g)] { m[k][0] += f * cross(v, o); txo(&mut m[k], 1, v, -f * s); }
        for k in [0, 2] { txo(&mut m[k], 2, o, g); m[k][5] = -g * s; }
        m
    }
    fn place(&self, z: &[f64; 5], i: Id) -> P {
        match i.0 { 0 => self.disc[i.1 as usize], 1 => (z[0] + self.off(i).0 .0, z[1]),
            _ => { let u = z[4]; let n = 1.0 + u * u; let (c, s) = ((1.0 - u * u) / n, 2.0 * u / n); let v = self.rect[i.1 as usize]; (z[2] + c * v.0 - s * v.1, z[3] + s * v.0 + c * v.1) } }
    }
    fn hull(&self, z: &[f64; 5], mask: u32) -> Vec<Id> {
        let mut p: Vec<(P, Id)> = (0..self.nd).map(|i| { let i = (i * ND / self.nd) as u8; (self.disc[i as usize], (0, i)) }).collect();
        if mask & 1 > 0 { for k in 0..2 { p.push((self.place(z, (1, k)), (1, k))); } }
        if mask & 2 > 0 { for k in 0..4 { p.push((self.place(z, (2, k)), (2, k))); } }
        p.sort_by(|a, b| a.0.partial_cmp(&b.0).unwrap());
        let half = |it: &mut dyn Iterator<Item = &(P, Id)>| { let mut h: Vec<(P, Id)> = vec![]; for &q in it {
            while h.len() >= 2 && cross(sub(h[h.len() - 1].0, h[h.len() - 2].0), sub(q.0, h[h.len() - 1].0)) <= 0.0 { h.pop(); } h.push(q); } h.pop(); h };
        let mut h = half(&mut p.iter()); h.extend(half(&mut p.iter().rev())); h.into_iter().map(|x| x.1).collect()
    }
    fn area(&self, z: &[f64; 5]) -> f64 { let h = self.hull(z, 3); (0..h.len()).map(|i| cross(self.place(z, h[i]), self.place(z, h[(i + 1) % h.len()]))).sum::<f64>() / 2.0 }
    /// Drops vertices until every neighbouring pair turns the right way over the whole box.
    fn wind(&self, b: &Bx, ids: &mut Vec<Id>) -> bool {
        let ok = |p: Id, q: Id| if p.0 == 0 && q.0 == 0 { cross(self.disc[p.1 as usize], self.disc[q.1 as usize]) > 0.0 } else { lower(&self.edge(p, q), b).0 > 1e-9 };
        let (mut i, mut clean) = (0, 0);
        while clean < ids.len() {
            let m = ids.len(); if m < 3 { return false; } i %= m; let k = (i + 1) % m;
            if ok(ids[i], ids[k]) { i = k; clean += 1; continue; }
            let tri = |a: Id, d: Id, c: Id| { let (a, d, c) = (self.place(&b.c, a), self.place(&b.c, d), self.place(&b.c, c)); cross(sub(d, a), sub(c, a)) };
            if tri(ids[(i + m - 1) % m], ids[i], ids[k]) <= tri(ids[i], ids[k], ids[(k + 1) % m]) { ids.remove(i); i = (i + m - 2) % (m - 1); } else { ids.remove(k); if k < i { i -= 1; } }
            clean = 0;
        }
        true
    }
    fn total(&self, ids: &[Id]) -> Poly { let mut m = [[0.0; 6]; 3]; for i in 0..ids.len() { let e = self.edge(ids[i], ids[(i + 1) % ids.len()]); for k in 0..3 { for l in 0..6 { m[k][l] += e[k][l]; } } } m[0][0] -= self.a2; m[2][0] -= self.a2; m }
    /// Closes the box (weights and lists) or names the variable to halve.
    fn bound(&self, b: &Bx) -> Result<Vec<(u32, Vec<Id>)>, usize> {
        let mut cuts: Vec<(Poly, Vec<Id>, f64, [f64; 5])> = vec![]; let (mut split, mut ratio, mut lead) = (0, f64::INFINITY, 3);
        let mut best = (f64::NEG_INFINITY, 0);
        for mask in [3, 2, 1] {
            let mut ids = self.hull(&b.c, mask); let raw = self.total(&ids); let (lb, at, _, _, sh) = lower(&raw, b);
            let r = (at - lb) / at; if at > 0.0 && r < ratio { ratio = r; lead = mask; let w = |i: usize| b.h[i] * if i == 4 { 0.06 } else { 0.35 }; split = (0..5).max_by(|&i, &j| (sh[i].max(self.floor * w(i))).partial_cmp(&sh[j].max(self.floor * w(j))).unwrap()).unwrap(); }
            if !self.wind(b, &mut ids) { continue; }
            let m = self.total(&ids); let (lb, at, rem, g, _) = lower(&m, b); if lb > 1e-9 { return Ok(vec![(65536, ids)]); }
            if lb > best.0 { best = (lb, cuts.len()); } cuts.push((m, ids, at - rem, g));
        }
        if cuts.is_empty() || ratio > self.reach { return Err(split); }
        let mut lam = vec![0.0; 24]; lam[best.1] = 1.0;
        for round in 0..8 {
            climb(&cuts, &mut lam, &b.h);
            let mut w: Vec<(i64, usize)> = (0..cuts.len()).map(|k| ((lam[k] * 65536.0f64).round() as i64, k)).filter(|x| x.0 > 0).collect();
            let s: i64 = w.iter().map(|x| x.0).sum(); w.iter_mut().max().unwrap().0 += 65536 - s;
            let mut m = [[0.0; 6]; 3]; for &(n, k) in &w { for i in 0..3 { for l in 0..6 { m[i][l] += n as f64 / 65536.0 * cuts[k].0[i][l]; } } }
            let (lb, _, _, g, _) = lower(&m, b); if lb > 1e-9 { return Ok(w.iter().map(|&(n, k)| (n as u32, cuts[k].1.clone())).collect()); }
            if round == 7 || cuts.len() > 20 { break; }
            let mut z = b.c; for i in 0..5 { z[i] -= b.h[i] * if g[i] > 0.0 { 1.0 } else if g[i] < 0.0 { -1.0 } else { 0.0 }; }
            for mask in [3, lead] { let mut ids = self.hull(&z, mask); if !self.wind(b, &mut ids) { continue; } let m = self.total(&ids); let (_, at, rem, g, _) = lower(&m, b); cuts.push((m, ids, at - rem, g)); if lead == 3 { break; } }
        }
        Err(split)
    }
}
/// Lower bound of a polynomial over a box; its value at the centre; what the terms past the first order lose; the slopes; each variable's share.
fn lower(m: &Poly, b: &Bx) -> (f64, f64, f64, [f64; 5], [f64; 5]) {
    let (c, h) = (&b.c, &b.h); let mut s = *m;
    for r in s.iter_mut() { let k = r[5]; r[0] += r[1] * c[0] + r[2] * c[1] + r[3] * c[2] + r[4] * c[3] + k * (c[0] * c[3] - c[1] * c[2]); r[1] += k * c[3]; r[2] -= k * c[2]; r[3] -= k * c[1]; r[4] += k * c[0]; }
    let u = c[4]; let (mut a, mut d) = ([0.0; 6], [0.0; 6]); for i in 0..6 { a[i] = s[0][i] + u * s[1][i] + u * u * s[2][i]; d[i] = s[1][i] + 2.0 * u * s[2][i]; } let e = s[2];
    let hh = h[0] * h[3] + h[1] * h[2]; let lin = |r: &[f64; 6]| (0..4).map(|i| r[i + 1].abs() * h[i]).sum::<f64>() + r[5].abs() * hh; let w = h[4];
    let g = [a[1], a[2], a[3], a[4], d[0]]; let first: f64 = (0..5).map(|i| g[i].abs() * h[i]).sum();
    let rem = a[5].abs() * hh + w * lin(&d) - w * w * (e[0] - lin(&e)).min(0.0);
    let mut sh = [0.0; 5]; for i in 0..5 { sh[i] = g[i].abs() * h[i]; } for i in 0..4 { let l = w * d[i + 1].abs() * h[i] / 2.0; sh[i] += l; sh[4] += l; }
    for (i, k) in [(0, 3), (1, 2)] { let l = a[5].abs() * h[i] * h[k] / 2.0; sh[i] += l; sh[k] += l; } sh[4] += w * w * (-e[0]).max(0.0);
    (a[0] - first - rem, a[0], rem, g, sh)
}
fn climb(c: &[(Poly, Vec<Id>, f64, [f64; 5])], lam: &mut [f64], h: &[f64; 5]) {
    let val = |a: f64, g: &[f64; 5]| a - (0..5).map(|i| g[i].abs() * h[i]).sum::<f64>();
    for _ in 0..24 {
        let (mut a, mut g) = (0.0, [0.0; 5]); for (k, c) in c.iter().enumerate() { a += lam[k] * c.2; for i in 0..5 { g[i] += lam[k] * c.3[i]; } }
        let mut best = (val(a, &g), 0, 0.0);
        for (k, ck) in c.iter().enumerate() { let mut t = |s: f64| if s > 0.0 && s <= 1.0 { let mut q = g; for i in 0..5 { q[i] += s * (ck.3[i] - g[i]); } let x = val(a + s * (ck.2 - a), &q); if x > best.0 + 1e-10 { best = (x, k, s); } };
            for i in 0..5 { let d = g[i] - ck.3[i]; if d != 0.0 { t(g[i] / d); } } t(1.0); }
        if best.2 == 0.0 { break; } for l in lam.iter_mut() { *l *= 1.0 - best.2; } lam[best.1] += best.2;
    }
}
fn env(k: &str, d: f64) -> f64 { std::env::var(k).ok().and_then(|x| x.parse().ok()).unwrap_or(d) }
fn main() {
    let a: Vec<String> = std::env::args().collect(); let th: f64 = a[1].parse().unwrap(); let s = a[2].parse::<f64>().unwrap() / L; let r = 166886.0; assert!(r < L / (2.0 * PI));
    let disc: Vec<P> = (0..ND).map(|i| { let t = 2.0 * PI * i as f64 / ND as f64; ((r * t.cos() + 1e-7 * t.cos().signum()).trunc() / L, (r * t.sin() + 1e-7 * t.sin().signum()).trunc() / L) }).collect();
    assert!(disc.iter().all(|p| (p.0 * p.0 + p.1 * p.1) * L * L <= r * r));
    let b = 0.25 - s; let pb = Pb { disc, rect: [(s, b), (-s, b), (-s, -b), (s, -b)], a2: 2.0 * th, floor: env("FLOOR", 0.1), reach: env("REACH", 4.0), nd: env("ND", 96.0) as usize };
    // A point at distance d gives half the disc's polygon and a triangle on each side of the line to it: area half + (r/L) d.
    let half: f64 = (24..72).map(|i| cross(pb.disc[i], pb.disc[i + 1])).sum::<f64>() / 2.0; let far = (th - half) / (r / L);
    let up = |m2: f64| (((far * far - m2).sqrt() * L / 8192.0).floor() + 1.0) * 8192.0 / L; let (u1, u2) = (up(0.0625), up(s * s + b * b));
    let mut st = vec![(Bx { c: [u1 / 2.0, u1 / 2.0, 0.0, 0.0, 0.0], h: [u1 / 2.0, u1 / 2.0, u2, u2, 1.0] }, 0)];
    let (mut n, mut closed, mut polys, mut edges, mut de, mut runs, mut least, mut deep) = (0u64, 0u64, 0, 0, 0, 0, 9.0f64, 0); let mut out = String::new(); let t = std::time::Instant::now();
    while let Some((bx, d)) = st.pop() {
        n += 1; deep = deep.max(d); let ar = pb.area(&bx.c); least = least.min(ar); if ar <= th { println!("refused: area {ar:.9} at {:?}", bx.c); return; }
        if n > env("MAX", 3e6) as u64 { println!("stopped at {n} boxes, {} open", st.len()); return; }
        match pb.bound(&bx) {
            Ok(w) => { closed += 1; polys += w.len(); write!(out, "c {}", w.len()).unwrap(); for (k, ids) in &w { write!(out, " {k} {}", ids.len()).unwrap(); for i in 0..ids.len() { let q = ids[(i + 1) % ids.len()]; edges += 1; if ids[i].0 == 0 && q.0 == 0 { de += 1; if q.1 as usize != (ids[i].1 as usize + 96 / pb.nd) % 96 { runs += 1; } } write!(out, " {}", ids[i].0 as usize * 100 + ids[i].1 as usize).unwrap(); } } out.push('\n'); }
            Err(j) => { writeln!(out, "s {j}").unwrap(); let (mut l, mut r) = (bx, bx); let h = bx.h[j] / 2.0; l.h[j] = h; r.h[j] = h; l.c[j] -= h; r.c[j] += h; st.push((r, d + 1)); st.push((l, d + 1)); }
        }
    }
    println!("A {th} a {} U {:.4} {:.4}: {n} boxes, {closed} closed, {:.2} polygons and {:.1} edges ({:.1} of the disc, {:.1} not neighbours) a closed box, depth {deep}, least area {least:.7}, {} bytes, {:.1?}", a[2], u1, u2,
        polys as f64 / closed as f64, edges as f64 / closed as f64, de as f64 / closed as f64, runs as f64 / closed as f64, out.len(), t.elapsed());
    if let Some(f) = a.get(3) { let q = |x: f64| (x * L).round() as i64; std::fs::write(f, format!("{} {} {}\n{out}", a[2], q(u1), q(u2))).unwrap(); }
}
