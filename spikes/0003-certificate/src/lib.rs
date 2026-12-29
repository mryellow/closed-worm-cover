//! Lower bounds on the hull area of a disc, a segment and up to three mirror-symmetric unit polygons over a box of placements.
//! From spikes/0002-better-shapes, with rounded weights, the square's quarter turn, and the lists that close a box kept.
//! Floating point throughout: evidence, not proof.
use std::f64::consts::PI;

pub const ND: usize = 96; // vertices of the polygon inscribed in the disc
pub const R: f64 = 1.0 / (2.0 * PI);
pub const NV: usize = 12; // 11 variables and a dummy (index 11) for what cannot move
const NONE: usize = 11;
pub const NB: usize = 5; // bodies, with the disc
pub const MV: usize = 8; // most vertices of a body
const MP: usize = (NB - 1) * MV;
#[inline] pub fn is_angle(i: usize) -> bool { i >= 4 && i % 3 == 1 }
type P = (f64, f64);

#[inline] fn cross(a: P, b: P) -> f64 { a.0 * b.1 - a.1 * b.0 }
#[inline] fn dot(a: P, b: P) -> f64 { a.0 * b.0 + a.1 * b.1 }
#[inline] fn sub(a: P, b: P) -> P { (a.0 - b.0, a.1 - b.1) }
#[inline] fn add(a: P, b: P) -> P { (a.0 + b.0, a.1 + b.1) }
#[inline] fn norm(a: P) -> f64 { dot(a, a).sqrt() }

/// Deliberate faults, for showing that the soundness test can fail (C4).
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Defect { None, NoSecondOrder, NoThirdOrder, NoWindingCheck, HalfSlope }

pub struct Problem {
    /// Body 0 is the disc. Body 1 is the segment, which never turns.
    pub verts: Vec<Vec<P>>,
    pub rad: Vec<f64>,
    /// Least vertex norm, for the starting box, and whether a half turn maps the body to itself.
    pub near: Vec<f64>,
    pub half: Vec<bool>,
    /// Whether a quarter turn maps the body to itself (QUARTER=0 ignores it).
    pub quarter: Vec<bool>,
    /// Weights are rounded to multiples of 2^-16 (QUANT=0: not).
    pub quant: bool,
    pub dim: usize,
    /// Tuning only, never soundness: least share of a variable, as a fraction of its worst-case slope.
    pub floor: f64,
    /// Tuning only: averaging is tried when loss / margin is at most this.
    pub reach: f64,
}

#[derive(Clone, Copy)]
pub struct Bx { pub c: [f64; NV], pub h: [f64; NV] }

/// Variables of body b: x, y, angle.
#[inline] pub fn vars(b: usize) -> [usize; 3] {
    match b { 0 => [NONE; 3], 1 => [0, 1, NONE], _ => [3 * b - 4, 3 * b - 3, 3 * b - 2] }
}

pub type Id = (u8, u8);

fn env(k: &str, d: f64) -> f64 { std::env::var(k).ok().and_then(|x| x.parse().ok()).unwrap_or(d) }

impl Problem {
    /// Body 1 is the segment; `shapes` are the vertices of the others, anticlockwise, with the origin inside.
    pub fn new(shapes: &[Vec<P>]) -> Self {
        assert!(shapes.len() + 2 <= NB && shapes.iter().all(|s| s.len() <= MV));
        let disc = (0..ND).map(|i| { let t = 2.0 * PI * i as f64 / ND as f64; (R * t.cos(), R * t.sin()) }).collect();
        let mut verts: Vec<Vec<P>> = vec![disc, vec![(0.25, 0.0), (-0.25, 0.0)]];
        verts.extend(shapes.iter().cloned());
        let rad = verts.iter().map(|v| v.iter().map(|&p| norm(p)).fold(0.0, f64::max)).collect();
        let near = verts.iter().map(|v| v.iter().map(|&p| norm(p)).fold(9.0, f64::min)).collect();
        let half = verts.iter().map(|v| v.iter().all(|p| v.iter().any(|q| norm(add(*p, *q)) < 1e-12))).collect();
        let quarter = verts.iter().map(|v| env("QUARTER", 1.0) > 0.0 && v.iter().all(|p| v.iter().any(|q| norm(add((-p.1, p.0), (-q.0, -q.1))) < 1e-12))).collect();
        Problem { quarter, quant: env("QUANT", 1.0) > 0.0, dim: 2 + 3 * shapes.len(), verts, rad, near, half, floor: env("FLOOR", 0.3), reach: env("REACH", 12.0) }
    }
    pub fn full(&self) -> u32 { (1 << (self.verts.len() - 1)) - 1 }

    /// A box outside which some single body already forces the area above `th`: with the origin inside the body,
    /// some vertex v has t.v >= 0, so t+v is at distance at least sqrt(|t|^2+|v|^2) from the disc's centre.
    pub fn root(&self, th: f64) -> Bx {
        let area = |s: f64| R * R * (PI - (R / s).acos()) + R * (s * s - R * R).sqrt();
        let (mut lo, mut hi) = (R, 2.0);
        for _ in 0..100 { let m = 0.5 * (lo + hi); if area(m) < th { lo = m } else { hi = m } }
        let (mut c, mut h) = ([0.0; NV], [0.0; NV]);
        for b in 1..self.verts.len() {
            let u = (hi * hi - self.near[b] * self.near[b]).sqrt() + 1e-3;
            let v = vars(b);
            if b == 1 { for i in 0..2 { c[v[i]] = u / 2.0; h[v[i]] = u / 2.0; } }
            else { for i in 0..2 { h[v[i]] = u; } let a = if self.quarter[b] { PI / 4.0 } else if self.half[b] { PI / 2.0 } else { PI }; c[v[2]] = a; h[v[2]] = a; }
        }
        c[NONE] = 0.0; h[NONE] = 0.0;
        Bx { c, h }
    }

    fn place(&self, z: &[f64; NV]) -> Placed {
        let mut p = Placed { t: [(0.0, 0.0); NB], v: [[(0.0, 0.0); MV]; NB] };
        for b in 1..self.verts.len() {
            let i = vars(b);
            p.t[b] = (z[i[0]], z[i[1]]);
            let (s, c) = z[i[2]].sin_cos();
            let (s, c) = if b == 1 { (0.0, 1.0) } else { (s, c) };
            for (j, q) in self.verts[b].iter().enumerate() { p.v[b][j] = (c * q.0 - s * q.1, s * q.0 + c * q.1); }
        }
        p
    }
    #[inline] fn pos(&self, pl: &Placed, id: Id) -> P {
        if id.0 == 0 { self.verts[0][id.1 as usize] } else { add(pl.t[id.0 as usize], pl.v[id.0 as usize][id.1 as usize]) }
    }

    /// Hull vertices, anticlockwise, of the disc and the bodies in `mask`. Points sorted by angle about the origin, which is
    /// inside, then one Graham pass from the farthest point.
    pub fn hull(&self, z: &[f64; NV], mask: u32, out: &mut Vec<Id>) {
        let pl = self.place(z);
        let mut mv: [(f64, Id, P); MP] = [(0.0, (0, 0), (0.0, 0.0)); MP];
        let mut n = 0;
        for b in 1..self.verts.len() { if mask >> (b - 1) & 1 == 1 { for j in 0..self.verts[b].len() {
            let p = self.pos(&pl, (b as u8, j as u8));
            if dot(p, p) <= R * R * 0.99 { continue; }
            let mut a = p.1.atan2(p.0); if a < 0.0 { a += 2.0 * PI; }
            let mut k = n; while k > 0 && mv[k - 1].0 > a { mv[k] = mv[k - 1]; k -= 1; }
            mv[k] = (a, (b as u8, j as u8), p); n += 1;
        } } }
        let mut all: [(Id, P); ND + MP] = [((0, 0), (0.0, 0.0)); ND + MP];
        let (mut m, mut k) = (0, 0);
        for i in 0..ND {
            let a = 2.0 * PI * i as f64 / ND as f64;
            while k < n && mv[k].0 < a { all[m] = (mv[k].1, mv[k].2); m += 1; k += 1; }
            all[m] = ((0, i as u8), self.verts[0][i]); m += 1;
        }
        while k < n { all[m] = (mv[k].1, mv[k].2); m += 1; k += 1; }
        let mut s = 0; let mut far = -1.0;
        for i in 0..m { let d = dot(all[i].1, all[i].1); if d > far { far = d; s = i; } }
        let mut st: [usize; ND + MP + 1] = [0; ND + MP + 1]; let mut l = 0;
        for i in 0..=m {
            let q = (s + i) % m;
            while l >= 2 {
                let (a, b) = (all[st[l - 2]].1, all[st[l - 1]].1);
                if cross(sub(b, a), sub(all[q].1, b)) <= 0.0 { l -= 1; } else { break; }
            }
            st[l] = q; l += 1;
        }
        out.clear();
        for i in 0..l - 1 { out.push(all[st[i]].0); }
    }

    /// Least cross product of consecutive vertices of `ids` at placement z: positive while the polygon winds once.
    pub fn least_turn(&self, ids: &[Id], z: &[f64; NV]) -> f64 {
        let pl = self.place(z);
        (0..ids.len()).map(|i| cross(self.pos(&pl, ids[i]), self.pos(&pl, ids[(i + 1) % ids.len()]))).fold(f64::INFINITY, f64::min)
    }

    /// Hull area by the fast hull, for the inner search.
    pub fn quick(&self, z: &[f64; NV], ids: &mut Vec<Id>) -> f64 {
        self.hull(z, self.full(), ids); let pl = self.place(z); let n = ids.len();
        (0..n).map(|i| cross(self.pos(&pl, ids[i]), self.pos(&pl, ids[(i + 1) % n]))).sum::<f64>() / 2.0
    }

    /// Hull area by an unrelated method (monotone chain on raw coordinates), used to check the rest.
    pub fn area(&self, z: &[f64; NV]) -> f64 {
        let pl = self.place(z);
        let mut p: Vec<P> = self.verts[0].clone();
        for b in 1..self.verts.len() { for j in 0..self.verts[b].len() { p.push(self.pos(&pl, (b as u8, j as u8))); } }
        p.sort_by(|a, b| a.partial_cmp(b).unwrap());
        let half = |it: &mut dyn Iterator<Item = &P>| { let mut h: Vec<P> = vec![]; for &q in it {
            while h.len() >= 2 && cross(sub(h[h.len() - 1], h[h.len() - 2]), sub(q, h[h.len() - 1])) <= 0.0 { h.pop(); } h.push(q); } h.pop(); h };
        let mut h = half(&mut p.iter()); h.extend(half(&mut p.iter().rev()));
        (0..h.len()).map(|i| cross(h[i], h[(i + 1) % h.len()])).sum::<f64>() / 2.0
    }

    /// Drops vertices until every consecutive pair stays anticlockwise about the origin over the whole box.
    fn keep_winding(&self, pl: &Placed, bx: &Bx, ids: &mut Vec<Id>) -> bool {
        let tau = |b: usize| { let v = vars(b); (bx.h[v[0]].hypot(bx.h[v[1]]), bx.h[v[2]]) };
        let ok = |a: Id, b: Id| {
            if a.0 == 0 && b.0 == 0 { let d = (b.1 as usize + ND - a.1 as usize) % ND; return d > 0 && 2 * d < ND; }
            let (p, q) = (self.pos(pl, a), self.pos(pl, b));
            let (ta, ha) = tau(a.0 as usize);
            let slack = if a.0 == b.0 { norm(sub(q, p)) * (ta + norm(pl.t[a.0 as usize]) * ha) } else {
                let (tb, hb) = tau(b.0 as usize);
                let da = ta + if a.0 == 0 { 0.0 } else { ha * norm(pl.v[a.0 as usize][a.1 as usize]) };
                let db = tb + if b.0 == 0 { 0.0 } else { hb * norm(pl.v[b.0 as usize][b.1 as usize]) };
                norm(p) * db + norm(q) * da + da * db };
            cross(p, q) > slack
        };
        let mut i = 0; let mut clean = 0;
        while clean < ids.len() {
            let m = ids.len(); if m < 4 { return false; }
            i %= m; let j = (i + 1) % m;
            if ok(ids[i], ids[j]) { i = j; clean += 1; continue; }
            let tri = |a: Id, b: Id, c: Id| { let (a, b, c) = (self.pos(pl, a), self.pos(pl, b), self.pos(pl, c)); cross(sub(b, a), sub(c, a)) };
            let lose_i = tri(ids[(i + m - 1) % m], ids[i], ids[j]);
            let lose_j = tri(ids[i], ids[j], ids[(j + 1) % m]);
            if lose_i <= lose_j { ids.remove(i); i = (i + m - 2) % (m - 1); } else { ids.remove(j); if j < i { i -= 1; } }
            clean = 0;
        }
        true
    }

    /// Expansion at the box's centre of the area of the polygon `ids`.
    fn expand(&self, pl: &Placed, bx: &Bx, ids: &[Id], d: Defect) -> Cut {
        let mut a = 0.0; let mut g = [0.0; NV]; let mut q = [[0.0f64; NV]; NV]; let mut third = 0.0;
        let m = ids.len();
        for i in 0..m {
            let (ia, ib) = (ids[i], ids[(i + 1) % m]);
            let (p, r) = (self.pos(pl, ia), self.pos(pl, ib));
            a += 0.5 * cross(p, r);
            let (ba, bb) = (ia.0 as usize, ib.0 as usize);
            if ba == 0 && bb == 0 { continue; }
            let (va, vb) = (vars(ba), vars(bb));
            if ba == bb {
                let (t, u) = (pl.t[ba], sub(r, p)); let [x, y, w] = va;
                g[x] += 0.5 * u.1; g[y] -= 0.5 * u.0; g[w] += 0.5 * dot(t, u);
                q[w][w] -= 0.25 * cross(t, u);
                q[x.min(w)][x.max(w)] += 0.5 * u.0; q[y.min(w)][y.max(w)] += 0.5 * u.1;
                let hw = bx.h[w]; let tau = bx.h[x].hypot(bx.h[y]);
                third += 0.5 * norm(u) * (norm(t) * hw * hw * hw / 6.0 + tau * hw * hw / 2.0);
            } else {
                let z = (0.0, 0.0);
                let v = if ba == 0 { z } else { pl.v[ba][ia.1 as usize] };
                let s = if bb == 0 { z } else { pl.v[bb][ib.1 as usize] };
                let ([xa, ya, wa], [xb, yb, wb]) = (va, vb);
                g[xa] += 0.5 * r.1; g[ya] -= 0.5 * r.0; g[yb] += 0.5 * p.0; g[xb] -= 0.5 * p.1;
                g[wa] -= 0.5 * dot(r, v); g[wb] += 0.5 * dot(p, s);
                q[wa][wa] -= 0.25 * cross(v, r); q[wb][wb] -= 0.25 * cross(p, s);
                let mut put = |i: usize, j: usize, c: f64| q[i.min(j)][i.max(j)] += c;
                put(xa, yb, 0.5); put(ya, xb, -0.5);
                put(xa, wb, 0.5 * s.0); put(ya, wb, 0.5 * s.1);
                put(xb, wa, -0.5 * v.0); put(yb, wa, -0.5 * v.1);
                put(wa, wb, 0.5 * cross(v, s));
                let (ha, hb) = (bx.h[wa], bx.h[wb]); let (nv, ns) = (norm(v), norm(s));
                let la = bx.h[xa].hypot(bx.h[ya]) + ha * nv; let lb = bx.h[xb].hypot(bx.h[yb]) + hb * ns;
                let (a2, b2) = (nv * ha * ha / 2.0, ns * hb * hb / 2.0);
                third += 0.5 * (norm(p) * b2 * hb / 3.0 + norm(r) * a2 * ha / 3.0 + la * b2 + a2 * lb + a2 * b2);
            }
        }
        if d == Defect::HalfSlope { for x in g.iter_mut() { *x *= 0.5; } }
        g[NONE] = 0.0;
        let mut share = [0.0; NV]; let mut rem = 0.0; // share: loss put down to each variable, for choosing the split
        for i in 0..NONE { for j in i..NONE {
            let l = if i == j { (-q[i][i]).max(0.0) * bx.h[i] * bx.h[i] } else { q[i][j].abs() * bx.h[i] * bx.h[j] };
            rem += l; share[i] += 0.5 * l; share[j] += 0.5 * l;
        } }
        if d == Defect::NoSecondOrder { rem = 0.0; }
        if d != Defect::NoThirdOrder { rem += third; }
        // What no single variable owns (the rest term, vertices dropped for winding) is shared out by width, so that a wide
        // variable is always split in the end.
        let wide = |i: usize| bx.h[i] * if is_angle(i) { 0.12 } else { 0.35 };
        let all: f64 = (0..NONE).map(wide).sum::<f64>() + 1e-300;
        for i in 0..NONE { share[i] += (g[i].abs() * bx.h[i]).max(self.floor * wide(i)) + third * wide(i) / all; }
        Cut { a, g, rem, share }
    }

    /// Lower bound over the box, and the variable to split if it does not reach `th`. `cuts_out` gets every polygon used.
    pub fn bound(&self, bx: &Bx, th: f64, d: Defect, w: &mut Work) -> (f64, usize) {
        let pl = self.place(&bx.c);
        w.cuts.clear(); w.polys.clear();
        let full = self.full();
        let (mut split, mut ratio, mut lead) = (0, f64::INFINITY, full);
        let mut best = f64::NEG_INFINITY; let mut bi = 0;
        for k in 0..full {
            let mask = full - k;
            self.hull(&bx.c, mask, &mut w.ids);
            let raw = self.expand(&pl, bx, &w.ids, d);
            let loss: f64 = raw.loss(&bx.h);
            if raw.a > th && loss / (raw.a - th) < ratio {
                ratio = loss / (raw.a - th); lead = mask;
                split = (0..self.dim).max_by(|&i, &j| raw.share[i].partial_cmp(&raw.share[j]).unwrap()).unwrap();
            }
            if !w.keep_all && raw.a - raw.rem < th - 0.02 { continue; }
            let before = w.ids.len();
            if d != Defect::NoWindingCheck && !self.keep_winding(&pl, bx, &mut w.ids) { continue; }
            let cut = if w.ids.len() == before { raw } else { self.expand(&pl, bx, &w.ids, d) };
            let v = cut.a - cut.loss(&bx.h);
            w.cuts.push(cut); w.polys.push(w.ids.clone());
            if v > best { best = v; bi = w.cuts.len() - 1; }
            if best > th { w.used.clear(); w.used.push((1 << 16, bi)); return (best, split); }
        }
        if w.cuts.is_empty() || (ratio > self.reach && !w.keep_all) { return (best, split); }
        // Weighted average: any weights are valid. Start at the best polygon, add the polygon of the model's own worst placement.
        let mut lam: [f64; 32] = [0.0; 32]; lam[bi] = 1.0;
        for round in 0..6 {
            best = best.max(climb(&w.cuts, &mut lam, &bx.h));
            if best > th {
                w.used = rounded(&lam); if !self.quant { break; }
                let mut l = [0.0; 32]; for &(n, k) in &w.used { l[k] = n as f64 / 65536.0; }
                let (a, g) = mix(&w.cuts, &l); let v = a - (0..NONE).map(|i| g[i].abs() * bx.h[i]).sum::<f64>();
                if v > th { best = v; break; } best = th; // so near that rounding undoes it
            }
            if round == 5 || w.cuts.len() + 2 > 32 { break; }
            let g = mix(&w.cuts, &lam).1;
            let mut z = bx.c; for i in 0..self.dim { z[i] -= bx.h[i] * if g[i] > 0.0 { 1.0 } else if g[i] < 0.0 { -1.0 } else { 0.0 }; }
            for mask in [full, lead] {
                self.hull(&z, mask, &mut w.ids);
                if d != Defect::NoWindingCheck && !self.keep_winding(&pl, bx, &mut w.ids) { continue; }
                let c = self.expand(&pl, bx, &w.ids, d); w.cuts.push(c); w.polys.push(w.ids.clone());
                if lead == full { break; }
            }
        }
        (best, split)
    }
}

struct Placed { t: [P; NB], v: [[P; MV]; NB] }

#[derive(Clone)]
pub struct Cut { pub a: f64, pub g: [f64; NV], pub rem: f64, share: [f64; NV] }
impl Cut {
    fn loss(&self, h: &[f64; NV]) -> f64 { self.rem + (0..NONE).map(|i| self.g[i].abs() * h[i]).sum::<f64>() }
}
#[derive(Default)]
pub struct Work {
    pub ids: Vec<Id>,
    pub cuts: Vec<Cut>,
    /// For tests: build every polygon, even one too weak to matter.
    pub keep_all: bool,
    /// For tests: the vertices of each polygon in `cuts`, kept with `keep_all`.
    pub polys: Vec<Vec<Id>>,
    /// What closed the last closed box: weights in units of 2^-16, and which of `polys`.
    pub used: Vec<(u32, usize)>,
}

/// Weights as whole multiples of 2^-16 adding to exactly 1. The largest takes what is left over.
fn rounded(lam: &[f64; 32]) -> Vec<(u32, usize)> {
    let mut u: Vec<(u32, usize)> = (0..32).map(|k| ((lam[k] * 65536.0).round() as u32, k)).filter(|x| x.0 > 0).collect();
    let sum: i64 = u.iter().map(|x| x.0 as i64).sum(); let m = u.iter_mut().max().unwrap(); m.0 = (m.0 as i64 + 65536 - sum) as u32; u
}

fn mix(c: &[Cut], lam: &[f64; 32]) -> (f64, [f64; NV]) {
    let (mut a, mut g) = (0.0, [0.0; NV]);
    for (k, c) in c.iter().enumerate() { if lam[k] > 0.0 { a += lam[k] * (c.a - c.rem); for i in 0..NONE { g[i] += lam[k] * c.g[i]; } } }
    (a, g)
}
/// Raises min over the box of the weighted average, one pair at a time, with an exact line search between breakpoints.
fn climb(c: &[Cut], lam: &mut [f64; 32], h: &[f64; NV]) -> f64 {
    let val = |a: f64, g: &[f64; NV]| a - (0..NONE).map(|i| g[i].abs() * h[i]).sum::<f64>();
    let (mut a, mut g) = mix(c, lam); let mut v = val(a, &g);
    for _ in 0..24 {
        let mut best = (v, 0usize, 0.0f64);
        for (k, ck) in c.iter().enumerate() {
            let ak = ck.a - ck.rem;
            let mut try_s = |s: f64| { if s > 0.0 && s <= 1.0 {
                let mut x = a + s * (ak - a); for i in 0..NONE { x -= (g[i] + s * (ck.g[i] - g[i])).abs() * h[i]; }
                if x > best.0 + 1e-9 { best = (x, k, s); } } };
            for i in 0..NONE { let den = g[i] - ck.g[i]; if den != 0.0 { try_s(g[i] / den); } }
            try_s(1.0);
        }
        if best.2 == 0.0 { break; }
        for l in lam.iter_mut() { *l *= 1.0 - best.2; } lam[best.1] += best.2;
        let m = mix(c, lam); a = m.0; g = m.1; v = val(a, &g);
    }
    v
}

pub struct Rng(pub u64);
impl Rng {
    pub fn next(&mut self) -> u64 { self.0 = self.0.wrapping_add(0x9E3779B97F4A7C15); let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58476D1CE4E5B9); z = (z ^ (z >> 27)).wrapping_mul(0x94D049BB133111EB); z ^ (z >> 31) }
    pub fn f(&mut self) -> f64 { (self.next() >> 11) as f64 / (1u64 << 53) as f64 }
}

#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Method { Sharp, WorstCase }

/// Some(split) if the box stays open.
pub fn visit(p: &Problem, m: Method, bx: &Bx, th: f64, w: &mut Work) -> Option<usize> {
    match m {
        Method::Sharp => { let (b, s) = p.bound(bx, th, Defect::None, w); if b > th { None } else { Some(s) } }
        Method::WorstCase => { // the slopes assumed when the search was first sized: 0.35 per unit of shift, 0.12 per radian
            p.hull(&bx.c, p.full(), &mut w.ids);
            let pl = p.place(&bx.c); let n = w.ids.len();
            let a: f64 = (0..n).map(|i| cross(p.pos(&pl, w.ids[i]), p.pos(&pl, w.ids[(i + 1) % n]))).sum::<f64>() / 2.0;
            let l = |i: usize| bx.h[i] * if is_angle(i) { 0.12 } else { 0.35 };
            if a - (0..p.dim).map(l).sum::<f64>() > th { None }
            else { Some((0..p.dim).max_by(|&i, &j| l(i).partial_cmp(&l(j)).unwrap()).unwrap()) }
        }
    }
}
pub fn halves(b: &Bx, s: usize) -> [Bx; 2] {
    let (mut l, mut r) = (*b, *b); let h = b.h[s] / 2.0;
    l.h[s] = h; r.h[s] = h; l.c[s] -= h; r.c[s] += h; [l, r]
}

/// Open children of every box in `pop`, over `threads` threads.
pub fn expand_all(p: &Problem, m: Method, pop: &[Bx], th: f64, threads: usize) -> Vec<Bx> {
    if pop.is_empty() { return vec![]; }
    let next = std::sync::atomic::AtomicUsize::new(0); let chunk = 256;
    std::thread::scope(|s| {
        let hs: Vec<_> = (0..threads).map(|_| s.spawn(|| {
            let (mut out, mut w) = (vec![], Work::default());
            loop {
                let i = next.fetch_add(chunk, std::sync::atomic::Ordering::Relaxed); if i >= pop.len() { break; }
                for b in &pop[i..(i + chunk).min(pop.len())] { if let Some(k) = visit(p, m, b, th, &mut w) { out.extend(halves(b, k)); } }
            }
            out
        })).collect();
        hs.into_iter().flat_map(|h| h.join().unwrap()).collect()
    })
}

pub struct Estimate { pub boxes: f64, pub visited: u64, pub depth: usize, pub closed: bool, pub secs: f64 }

/// Unbiased estimate of the tree's size: walk it by levels, and when a level passes `cap` keep a uniform sample and scale up.
/// Exact when no level passes `cap`.
pub fn estimate(p: &Problem, m: Method, th: f64, cap: usize, threads: usize, seed: u64, max_secs: f64) -> Estimate {
    estimate_from(p, m, vec![p.root(th)], th, cap, threads, seed, max_secs)
}
/// The same for the trees under the boxes of `pop`.
pub fn estimate_from(p: &Problem, m: Method, mut pop: Vec<Bx>, th: f64, cap: usize, threads: usize, seed: u64, max_secs: f64) -> Estimate {
    let t = std::time::Instant::now(); let mut g = Rng(seed);
    let (mut w, mut boxes, mut visited, mut depth) = (1.0, 0.0, 0u64, 0);
    while !pop.is_empty() && depth < 400 && t.elapsed().as_secs_f64() < max_secs {
        boxes += w * pop.len() as f64; visited += pop.len() as u64; depth += 1;
        pop = expand_all(p, m, &pop, th, threads);
        if pop.len() > cap {
            w *= pop.len() as f64 / cap as f64;
            for i in 0..cap { let j = i + (g.next() % (pop.len() - i) as u64) as usize; pop.swap(i, j); }
            pop.truncate(cap);
        }
    }
    Estimate { boxes, visited, depth, closed: pop.is_empty(), secs: t.elapsed().as_secs_f64() }
}

/// A mirror-symmetric polygon of perimeter 1 from half its outline: (x_i, y_i) with y_i >= 0, mirrored in the x axis. The hull is
/// taken, and the origin is put at the mean of the vertices.
pub fn mirrored(half: &[P]) -> Vec<P> {
    let mut p: Vec<P> = half.iter().flat_map(|&(x, y)| [(x, y.abs()), (x, -y.abs())]).collect();
    p.sort_by(|a, b| a.partial_cmp(b).unwrap());
    let run = |it: Vec<P>| { let mut h: Vec<P> = vec![]; for q in it {
        while h.len() >= 2 && cross(sub(h[h.len() - 1], h[h.len() - 2]), sub(q, h[h.len() - 1])) <= 1e-12 { h.pop(); } h.push(q); } h.pop(); h };
    let mut h = run(p.clone()); p.reverse(); h.extend(run(p));
    let n = h.len(); let l: f64 = (0..n).map(|i| norm(sub(h[i], h[(i + 1) % n]))).sum();
    let c = h.iter().fold((0.0, 0.0), |a, &b| add(a, b)); let c = (c.0 / n as f64, c.1 / n as f64);
    h.iter().map(|&q| ((q.0 - c.0) / l, (q.1 - c.1) / l)).collect()
}
/// "r:W" is a rectangle of width W; "m:x,y,x,y,.." is `mirrored`.
pub fn shape(s: &str) -> Vec<P> {
    let v: Vec<f64> = s[2..].split(',').map(|x| x.parse().unwrap()).collect();
    if s.starts_with("r:") { let (a, b) = (v[0] / 2.0, (0.5 - v[0]) / 2.0); vec![(a, b), (-a, b), (-a, -b), (a, -b)] }
    else { mirrored(&v.chunks(2).map(|c| (c[0], c[1])).collect::<Vec<_>>()) }
}
