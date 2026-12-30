//! Least hull of the exact disc of radius 1/(2 pi) and polygons, with slopes in the polygons' corners. Body 0 has its angle fixed at 0.
use crate::*;
pub const R: f64 = 0.15915494309189535;
#[derive(Clone)]
pub struct DSet { pub k: Vec<Vec<P>> }
#[derive(Clone, Debug)]
pub struct Arr { pub f: f64, pub x: Vec<f64>, pub fl: u64 }
fn jj(a: P) -> P { [-a[1], a[0]] }
/// Boundary of the hull: straight edges (from, to, index of from or MAX, index of to or MAX) and the area.
struct Out { area: f64, edges: Vec<(P, P, usize, usize)>, on: Vec<usize> }
fn pang(p: P) -> f64 { let a = p[1].abs() / (p[0].abs() + p[1].abs()); match (p[0] >= 0.0, p[1] >= 0.0) { (true, true) => a, (false, true) => 2.0 - a, (false, false) => 2.0 + a, _ => 4.0 - a } }
fn direct(a: P, c: P, tol: f64) -> bool { let l = norm(sub(c, a)); l > 0.0 && cross(a, c) >= (R - tol) * l }
fn tang(p: P, sg: f64) -> P { let s2 = dot(p, p); let h = (s2 - R * R).max(0.0).sqrt() * R / s2 * sg; let q = R * R / s2; let j = jj(p); [q * p[0] + h * j[0], q * p[1] + h * j[1]] }
fn covered(a: P, b: P, c: P, tol: f64) -> bool {
    if direct(a, c, tol) { return cross(sub(c, a), sub(b, a)) >= 0.0; }
    if cross(a, b) >= 0.0 && dot(a, b) > 0.0 { let t = tang(a, 1.0); if cross(b, t) >= 0.0 && cross(sub(t, a), sub(b, a)) >= 0.0 { return true; } }
    if cross(b, c) >= 0.0 && dot(c, b) > 0.0 { let t = tang(c, -1.0); if cross(t, b) >= 0.0 && cross(sub(c, t), sub(b, t)) >= 0.0 { return true; } }
    false
}
fn wrap(p: &[P], skip: &[bool], tol: f64) -> Out {
    let mut o: Vec<(f64, usize)> = Vec::with_capacity(p.len()); let (mut far, mut fi) = (R * R * (1.0 + 1e-15), usize::MAX);
    for (i, &q) in p.iter().enumerate() { let s = dot(q, q); if s > R * R * (1.0 + 1e-15) && !(i < skip.len() && skip[i]) { o.push((pang(q), i)); if s > far { far = s; fi = i; } } }
    if o.is_empty() { return Out { area: std::f64::consts::PI * R * R, edges: vec![], on: vec![] }; }
    o.sort_unstable_by(|a, b| a.partial_cmp(b).unwrap()); let st0 = o.iter().position(|q| q.1 == fi).unwrap(); let n = o.len(); let mut st: Vec<usize> = Vec::with_capacity(n + 1); st.push(fi);
    for z in 1..=n { let c = o[(st0 + z) % n].1; while st.len() >= 2 && covered(p[st[st.len() - 2]], p[st[st.len() - 1]], p[c], tol) { st.pop(); } if z < n { st.push(c); } }
    let m = st.len(); let mut area = 0.0; let mut edges = Vec::with_capacity(2 * m);
    for i in 0..m { let (ia, ic) = (st[i], st[(i + 1) % m]); let (a, c) = (p[ia], p[ic]);
        if m > 1 && direct(a, c, tol) { area += cross(a, c); edges.push((a, c, ia, ic)); }
        else { let (t, u) = (tang(a, 1.0), tang(c, -1.0)); let mut w = cross(t, u).atan2(dot(t, u)); if w < -1e-7 { w += 2.0 * std::f64::consts::PI; } area += cross(a, t) + cross(u, c) + R * R * w; edges.push((a, t, ia, usize::MAX)); edges.push((u, c, usize::MAX, ic)); } }
    Out { area: area / 2.0, edges, on: st }
}
const TU: f64 = 4.0;
impl DSet {
    pub fn dim(&self) -> usize { 3 * self.k.len() }
    pub fn np(&self) -> usize { self.k.iter().map(|k| k.len()).sum() }
    pub fn pts(&self, x: &[f64], fl: u64, o: &mut Vec<P>) { o.clear(); for (b, k) in self.k.iter().enumerate() { let (s, c) = (TU * x[3 * b + 2]).sin_cos(); let e = if fl >> b & 1 == 1 { -1.0 } else { 1.0 };
        for v in k { let y = e * v[1]; o.push([c * v[0] - s * y + x[3 * b], s * v[0] + c * y + x[3 * b + 1]]); } } }
    /// Adds w times the slope d of point i to the slopes in x and, if given, in the corners.
    fn add(&self, i: usize, own: &[usize], p: &[P], x: &[f64], fl: u64, d: P, g: &mut [f64], gk: Option<&mut [f64]>) { let b = own[i]; g[3 * b] += d[0]; g[3 * b + 1] += d[1]; if b > 0 { g[3 * b + 2] += TU * cross([p[i][0] - x[3 * b], p[i][1] - x[3 * b + 1]], d); }
        if let Some(gk) = gk { let (s, c) = (TU * x[3 * b + 2]).sin_cos(); let e = if fl >> b & 1 == 1 { -1.0 } else { 1.0 }; gk[2 * i] += c * d[0] + s * d[1]; gk[2 * i + 1] += e * (-s * d[0] + c * d[1]); } }
    pub fn own(&self) -> Vec<usize> { self.k.iter().enumerate().flat_map(|(b, k)| vec![b; k.len()]).collect() }
    pub fn eval(&self, own: &[usize], x: &[f64], fl: u64, g: &mut [f64], p: &mut Vec<P>) -> f64 { self.pts(x, fl, p); let o = wrap(p, &[], 0.0); g.iter_mut().for_each(|v| *v = 0.0); self.slopes(&o, own, p, x, fl, g, None); o.area }
    fn slopes(&self, o: &Out, own: &[usize], p: &[P], x: &[f64], fl: u64, g: &mut [f64], mut gk: Option<&mut [f64]>) {
        for &(a, c, ia, ic) in &o.edges { if ia != usize::MAX { self.add(ia, own, p, x, fl, [c[1] / 2.0, -c[0] / 2.0], g, gk.as_deref_mut()); } if ic != usize::MAX { self.add(ic, own, p, x, fl, [-a[1] / 2.0, a[0] / 2.0], g, gk.as_deref_mut()); } } }
    pub fn descend(&self, x: &mut Vec<f64>, fl: u64, rounds: usize) -> f64 { let own = self.own(); let n = self.dim(); let mut pb = vec![]; let mut g = vec![0.0; n]; let mut f = self.eval(&own, x, fl, &mut g, &mut pb);
        let (mut h, mut d, mut y, mut ng, mut s, mut u, mut hu) = (vec![0.0; n * n], vec![0.0; n], vec![0.0; n], vec![0.0; n], vec![0.0; n], vec![0.0; n], vec![0.0; n]);
        for _ in 0..rounds { let f0 = f; h.iter_mut().for_each(|v| *v = 0.0); for i in 0..n { h[i * n + i] = 0.05; } let mut first = true;
            for _ in 0..60 * n.min(20) { for i in 0..n { d[i] = -h[i * n..i * n + n].iter().zip(&g).map(|(a, b)| a * b).sum::<f64>(); } let sl: f64 = d.iter().zip(&g).map(|(a, b)| a * b).sum(); if !(sl < -1e-18) { break; }
                let (mut lo, mut hi, mut t) = (0.0, f64::MAX, 1.0); let mut ok = false; let mut nf = f;
                for _ in 0..40 { for i in 0..n { y[i] = x[i] + t * d[i]; } nf = self.eval(&own, &y, fl, &mut ng, &mut pb); let ns: f64 = d.iter().zip(&ng).map(|(a, b)| a * b).sum();
                    if !(nf <= f + 1e-4 * t * sl) { hi = t; } else if ns < 0.9 * sl { lo = t; } else { ok = true; break; } t = if hi < f64::MAX { (lo + hi) / 2.0 } else { 2.0 * lo }; }
                if !ok { if nf < f { x.copy_from_slice(&y); f = nf; g.copy_from_slice(&ng); } break; }
                for i in 0..n { s[i] = y[i] - x[i]; u[i] = ng[i] - g[i]; } let su: f64 = s.iter().zip(&u).map(|(a, b)| a * b).sum();
                if su > 1e-300 { if first { let uu: f64 = u.iter().map(|a| a * a).sum(); for i in 0..n { h[i * n + i] = su / uu; } first = false; }
                    for i in 0..n { hu[i] = h[i * n..i * n + n].iter().zip(&u).map(|(a, b)| a * b).sum(); } let uhu: f64 = u.iter().zip(&hu).map(|(a, b)| a * b).sum(); let c = (1.0 + uhu / su) / su;
                    for i in 0..n { let (a, b) = (c * s[i] - hu[i] / su, s[i] / su); for j in 0..n { h[i * n + j] += a * s[j] - b * hu[j]; } } }
                let gain = f - nf; x.copy_from_slice(&y); f = nf; g.copy_from_slice(&ng); if gain < 1e-15 { break; } }
            if f0 - f < 1e-11 { break; } }
        f }
    pub fn random(&self, g: &mut Rng) -> (Vec<f64>, u64) { let mut x: Vec<f64> = (0..self.dim()).map(|i| if i % 3 == 2 { 2.0 * PI * g.f() / TU } else { 0.2 * (g.f() - 0.5) }).collect(); x[2] = 0.0; (x, g.next()) }
    pub fn least(&self, warm: &[Arr], shaken: usize, fresh: usize, threads: usize, seed: u64) -> Vec<Arr> {
        let next = std::sync::atomic::AtomicUsize::new(0); let all = std::sync::Mutex::new(vec![]); let shaken = if warm.is_empty() { 0 } else { shaken }; let tot = warm.len() + shaken + fresh;
        let work = || loop { let i = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed); if i >= tot { break; } let mut g = Rng(seed.wrapping_mul(1000003).wrapping_add(i as u64 * 15485863)); g.next();
            let (mut x, fl) = if i < warm.len() { (warm[i].x.clone(), warm[i].fl) } else if i < warm.len() + shaken { let w = &warm[i % warm.len()]; let (mut x, mut fl) = (w.x.clone(), w.fl); let size = 0.1 * g.f() * g.f(); for (j, v) in x.iter_mut().enumerate() { if j != 2 { *v += size * g.gauss(); } }
                if g.f() < 0.6 && self.k.len() > 1 { let b = 1 + g.next() as usize % (self.k.len() - 1); x[3 * b] = 0.15 * (g.f() - 0.5); x[3 * b + 1] = 0.15 * (g.f() - 0.5); x[3 * b + 2] = 2.0 * PI * g.f() / TU; fl ^= (g.next() & 1) << b; } (x, fl) } else { self.random(&mut g) };
            let f = self.descend(&mut x, fl, 3); all.lock().unwrap().push(Arr { f, x, fl }); };
        if threads == 1 { work(); } else { std::thread::scope(|sc| for _ in 0..threads { sc.spawn(work); }); }
        let mut v = all.into_inner().unwrap(); v.sort_by(|a, b| a.f.partial_cmp(&b.f).unwrap()); v }
    /// Slope of a local least hull in the corners. At a kink the area is a base plus positive parts; their weights are those that cancel the slope in x. Also the size of what is left.
    pub fn slope(&self, a: &Arr) -> (Vec<f64>, f64) { let own = self.own(); let mut p = vec![]; self.pts(&a.x, a.fl, &mut p); let n = self.dim(); let m = p.len(); let mut skip = vec![false; m]; let near = 1e-6;
        let mut o = wrap(&p, &skip, near);
        loop { let e = &o.edges; let l = e.len(); let mut out = None; // the softest vertex
            for i in 0..l { let (a0, b0, _, ib) = e[i]; let (_, c0, ia, _) = e[(i + 1) % l]; if ib == usize::MAX || ia != ib { continue; } let d = sub(c0, a0); let h = cross(sub(b0, a0), d) / norm(d).max(1e-12); if h < near && out.map_or(true, |(z, _)| h < z) { out = Some((h, ib)); } }
            match out { Some((_, i)) => { skip[i] = true; o = wrap(&p, &skip, near); } None => break } }
        let mut g = vec![0.0; n]; let mut gk = vec![0.0; 2 * m]; self.slopes(&o, &own, &p, &a.x, a.fl, &mut g, Some(&mut gk));
        // each edge with near points: one column for every set of them raised together; the weights of an edge's columns add up to at most 1
        let mut cols: Vec<(Vec<f64>, Vec<f64>)> = vec![]; let mut grp: Vec<Vec<usize>> = vec![];
        for &(a0, b0, ia, ib) in &o.edges { let d = sub(b0, a0); let l = norm(d); if l < 1e-9 { continue; } let nn = [d[1] / l, -d[0] / l]; let mut on: Vec<(f64, usize)> = vec![];
            for i in 0..m { if i == ia || i == ib || o.on.contains(&i) { continue; } let q = sub(p[i], a0); let (h, t) = (dot(q, nn), dot(q, d) / l); if h > -near && t > -near && t < l + near { on.push((t.clamp(0.0, l), i)); } }
            if ia != usize::MAX && ib != usize::MAX && dot(a0, nn) - R < near { let t = -dot(a0, d) / l; if t > 0.0 && t < l { on.push((t, usize::MAX)); } }
            if on.is_empty() { continue; } on.sort_by(|a, b| a.partial_cmp(b).unwrap()); on.truncate(6); let mut gr = vec![];
            for set in 1..1usize << on.len() { let e: Vec<(f64, usize)> = (0..on.len()).filter(|j| set >> j & 1 == 1).map(|j| on[j]).collect(); let (mut kx, mut kk) = (vec![0.0; n], vec![0.0; 2 * m]); let (mut fa, mut fb) = (0.0, 0.0);
                for (z, &(t, i)) in e.iter().enumerate() { let c = (if z + 1 < e.len() { e[z + 1].0 } else { l } - if z > 0 { e[z - 1].0 } else { 0.0 }) / 2.0; fa += c * (1.0 - t / l); fb += c * t / l; if i != usize::MAX { self.add(i, &own, &p, &a.x, a.fl, [c * nn[0], c * nn[1]], &mut kx, Some(&mut kk)); } }
                if ia != usize::MAX { self.add(ia, &own, &p, &a.x, a.fl, [-fa * nn[0], -fa * nn[1]], &mut kx, Some(&mut kk)); } if ib != usize::MAX { self.add(ib, &own, &p, &a.x, a.fl, [-fb * nn[0], -fb * nn[1]], &mut kx, Some(&mut kk)); }
                gr.push(cols.len()); cols.push((kx, kk)); }
            gr.push(cols.len()); cols.push((vec![0.0; n], vec![0.0; 2 * m])); grp.push(gr); }
        let c = cols.len(); let mut w = vec![0.0; c]; for q in &grp { w[*q.last().unwrap()] = 1.0; } let q: Vec<Vec<f64>> = (0..c).map(|i| (0..c).map(|j| cols[i].0.iter().zip(&cols[j].0).map(|(a, b)| a * b).sum()).collect()).collect(); let mut r: Vec<f64> = (0..c).map(|i| cols[i].0.iter().zip(&g).map(|(a, b)| a * b).sum()).collect();
        for _ in 0..1000 { let mut mv = 0.0f64; for gr in &grp { for _ in 0..3 { let (mut lo, mut hi) = (gr[0], usize::MAX); for &i in gr { if r[i] < r[lo] { lo = i; } if w[i] > 0.0 && (hi == usize::MAX || r[i] > r[hi]) { hi = i; } }
            if hi == usize::MAX || r[hi] - r[lo] < 1e-13 { break; } let cur = q[lo][lo] + q[hi][hi] - 2.0 * q[lo][hi]; let d = if cur > 1e-300 { ((r[hi] - r[lo]) / cur).min(w[hi]) } else { w[hi] }; w[lo] += d; w[hi] -= d; if w[hi] < 1e-14 { w[hi] = 0.0; } mv = mv.max(d); for j in 0..c { r[j] += d * (q[j][lo] - q[j][hi]); } } } if mv < 1e-8 { break; } }
        for i in 0..c { for j in 0..n { g[j] += w[i] * cols[i].0[j]; } for j in 0..2 * m { gk[j] += w[i] * cols[i].1[j]; } }
        // length stays 1: the curve is scaled back after a move
        let mut z = 0; for k in &self.k { let n = k.len(); let gv: f64 = (0..n).map(|i| gk[2 * (z + i)] * k[i][0] + gk[2 * (z + i) + 1] * k[i][1]).sum(); for i in 0..n { let j = (i + 1) % n; let d = sub(k[j], k[i]); let r = norm(d).max(1e-12); for x in 0..2 { gk[2 * (z + i) + x] += gv * d[x] / r; gk[2 * (z + j) + x] -= gv * d[x] / r; } } z += n; }
        (gk, norm_v(&g)) }
    /// Bodies with a corner on the hull or within 1e-6 of an edge.
    pub fn touching(&self, a: &Arr) -> Vec<usize> { let own = self.own(); let mut p = vec![]; self.pts(&a.x, a.fl, &mut p); let o = wrap(&p, &[], 0.0); let mut t: Vec<usize> = vec![]; for i in 0..p.len() { if o.on.contains(&i) || o.edges.iter().any(|&(a, b, _, _)| { let d = sub(b, a); let l = norm(d); l > 1e-9 && cross(sub(p[i], a), d) / l > -1e-6 && dot(sub(p[i], a), d) > 0.0 && dot(sub(p[i], a), d) < l * l }) { t.push(own[i]); } } t.dedup(); t }
    /// The hull as points, its arcs cut in steps of about 6 degrees.
    pub fn hull_points(&self, a: &Arr) -> Vec<P> { let mut p = vec![]; self.pts(&a.x, a.fl, &mut p); for i in 0..60 { let t = i as f64 * PI / 30.0; p.push([R * t.cos(), R * t.sin()]); } hull(&p).iter().map(|&i| p[i]).collect() }
}
pub fn norm_v(g: &[f64]) -> f64 { g.iter().map(|x| x * x).sum::<f64>().sqrt() }
pub fn read(f: &str) -> Vec<Vec<P>> { std::fs::read_to_string(f).unwrap().lines().filter(|l| !l.trim().is_empty() && !l.starts_with('#')).map(|l| l.split_whitespace().map(|q| { let (a, b) = q.split_once(',').unwrap(); [a.parse().unwrap(), b.parse().unwrap()] }).collect()).collect() }
pub fn write(f: &str, head: &str, k: &[Vec<P>]) { std::fs::write(f, format!("# {head}\n# disc of radius 1/(2 pi) also belongs to the set; one closed polygon per line, length 1\n{}\n", k.iter().map(|k| k.iter().map(|p| format!("{:.10},{:.10}", p[0], p[1])).collect::<Vec<_>>().join(" ")).collect::<Vec<_>>().join("\n"))).unwrap(); }
