//! tree <dir> <goal in 1/10000> <secs> <threads> <x,y ..>: writes a tree for tree-check. Run it again to go on: it keeps each part, and each minute (SAVE=secs) the unfinished ones as half-*.
use cover::{*, pattern::{least_length, Fail, Rel}, save::keep}; use std::sync::{atomic::*, Mutex}; use tree_check as tc;
fn tries() -> usize { static T: std::sync::OnceLock<usize> = std::sync::OnceLock::new(); *T.get_or_init(|| std::env::var("TRY").ok().map_or(1, |x| x.parse().unwrap())) }
struct Job { s: Shape, rels: Vec<Rel>, ip: tc::Poly, ir: Vec<tc::Relation>, goal: i128, g: f64 }
type Path = Vec<(tc::Turn, usize)>;
#[derive(Clone)] struct Node { path: Path, v: f64, k: Vec<P>, act: Vec<usize> }
enum Kid { Leaf(Vec<u8>), Open(Node) }
fn angle(t: tc::Turn) -> f64 { t.quarter as f64 * std::f64::consts::FRAC_PI_2 + 2.0 * (t.a as f64 / tc::N as f64).atan() }
fn turn(th: f64, flip: bool) -> tc::Turn { let h = std::f64::consts::FRAC_PI_2; let q = (th / h).round(); tc::Turn { flip, quarter: (q as i64).rem_euclid(4) as u8, a: (((th - q * h) / 2.0).tan() * tc::N as f64).round() as i16 } }
impl Job {
    fn new(pts: &[P], goal: i128) -> Self { let s = Shape::of_points(pts); let ip = tc::Poly { n: s.n.iter().map(|n| [(n[0] * 4096.0).round() as i128, (n[1] * 4096.0).round() as i128]).collect(), c: s.c.iter().map(|c| (c * 4096.0 * 1048576.0).round() as i128).collect() }; Job::whole(ip, goal) }
    fn whole(ip: tc::Poly, goal: i128) -> Self { let ir = tc::relations(&ip); let f = |v: &tc::V| (v[0] as f64).hypot(v[1] as f64); // the same shape in floating point, with the same order of edges
        let s = Shape { phi: ip.n.iter().map(|n| (n[1] as f64).atan2(n[0] as f64).rem_euclid(2.0 * std::f64::consts::PI)).collect(), c: ip.n.iter().zip(&ip.c).map(|(n, c)| *c as f64 / 1048576.0 / f(n)).collect(), n: ip.n.iter().map(|n| [n[0] as f64 / f(n), n[1] as f64 / f(n)]).collect() };
        let rels = ir.iter().map(|r| { let u: Vec<f64> = r.e.iter().zip(&r.mu).map(|(&j, &m)| m as f64 * f(&ip.n[j])).collect(); let t: f64 = u.iter().sum(); let mu: Vec<f64> = u.iter().map(|x| x / t).collect(); let c = r.e.iter().zip(&mu).map(|(&j, m)| m * s.c[j]).sum(); Rel { e: r.e.clone(), mu, c } }).collect();
        Job { s, rels, ip, ir, goal, g: goal as f64 / 1e4 } }
    /// Weights for a path, from the steps `act` that had weight before and the last one. Steps that the guiding curve then breaks are put back.
    fn solve(&self, path: Path, act: &[usize]) -> Kid { let pat: Vec<Fail> = path.iter().map(|&(t, r)| Fail { th: angle(t), flip: t.flip, rel: r }).collect(); let mut on: Vec<usize> = act.to_vec(); if on.last() != Some(&(path.len() - 1)) { on.push(path.len() - 1); }
        let (v, w, k) = loop { let p: Vec<Fail> = on.iter().map(|&i| pat[i].clone()).collect(); let (v, w, k) = least_length(&self.s, &self.rels, &p, self.g + 3e-5); let mut bad = (1e-4, usize::MAX);
            if v < self.g { for i in 0..pat.len() { if on.contains(&i) { continue; } let q = place(&k, pat[i].th, pat[i].flip); let e = &self.rels[pat[i].rel]; let h: f64 = e.e.iter().zip(&e.mu).map(|(&j, m)| m * q.iter().map(|&x| dot(x, self.s.n[j])).fold(f64::MIN, f64::max)).sum(); let d = (e.c - h) / e.c; if d > bad.0 { bad = (d, i); } } }
            if bad.1 == usize::MAX { let mut full = vec![0.0; pat.len()]; for (&i, x) in on.iter().zip(&w) { full[i] = *x; } break (v, full, k); } on.push(bad.1); on.sort(); };
        let m = w.iter().cloned().fold(0.0, f64::max); on.retain(|&i| w[i] > 1e-3 * m);
        if v >= self.g { // whole weights: those of the checker have other lengths of mu and turn
            let x: Vec<f64> = path.iter().zip(&w).map(|(&(t, r), w)| { let i = &self.ir[r]; let c = i.c as f64 * ((tc::N * tc::N + t.a as i128 * t.a as i128) as f64); w * self.rels[r].c / c }).collect(); let m = x.iter().cloned().fold(0.0, f64::max); let q: Vec<u16> = x.iter().map(|x| (x / m * 65535.0).round() as u16).collect();
            let (p, _) = tc::polygon(&self.ip, &self.ir, &path, &q); let sh = tc::shift(&p); let f: Vec<P> = p.iter().map(|c| [(c[0] >> sh) as f64, (c[1] >> sh) as f64]).collect(); let z = centre(&f); let z = [(z[0] / 1024.0).round() as i32, (z[1] / 1024.0).round() as i32];
            if tc::leaf(&self.ip, &self.ir, &path, &q, z, self.goal) { let mut b = vec![0u8]; for x in &q { b.extend(x.to_le_bytes()); } for x in z { b.extend(x.to_le_bytes()); } return Kid::Leaf(b); } }
        Kid::Open(Node { path, v, k, act: on }) }
    /// The best branch at a node: its turn and children. Err is a curve that fits nowhere at a length under the goal.
    fn split(&self, n: &Node) -> Result<(tc::Turn, Vec<Kid>), String> { if n.path.is_empty() { let t = turn(0.0, false); return Ok((t, (0..self.rels.len()).map(|r| self.solve(vec![(t, r)], &[])).collect())); }
        let u = unit(&tidy(&n.k)); let len = length(&n.k); let ps = peaks(&self.s, &u, 60, 0.12); if ps[0].lam < len && len < self.g { return Err(format!("a curve of length {len:.6} fits only up to {:.6}: {u:?}", ps[0].lam)); }
        let mut best: Option<(f64, tc::Turn, Vec<Kid>)> = None;
        let new = ps.iter().map(|p| turn(p.parts[0].1.th, p.parts[0].1.flip)).filter(|t| n.path.iter().all(|x| x.0 != *t)); // a turn already on the path tells nothing new
        for t in new.take(tries()) { let lim = best.as_ref().map_or(f64::MAX, |b| b.0); let (mut sc, mut kids) = (0.0, vec![]);
            for r in 0..self.rels.len() { let mut q = n.path.clone(); q.push((t, r)); let k = self.solve(q, &n.act); if let Kid::Open(o) = &k { sc += ((self.g - o.v) * 60.0).exp(); } kids.push(k); if sc >= lim { break; } }
            if sc < lim { let z = sc == 0.0; best = Some((sc, t, kids)); if z { break; } } }
        best.map(|b| (b.1, b.2)).ok_or(format!("no new turn at length {:.6} of goal, depth {}", n.v, n.path.len())) }
    /// Writes the tree under a node. `old` is the start of the same tree from an earlier run: its whole subtrees are copied, and only the path to its end is solved again.
    fn write(&self, n: &Node, out: &mut Vec<u8>, old: &[u8], tick: &mut dyn FnMut(&[u8]) -> bool) -> Result<bool, String> { if tick(out) { return Ok(false); }
        if old.len() >= 4 && old[0] == 1 { let t = tc::Turn { flip: old[1] & 4 != 0, quarter: old[1] & 3, a: i16::from_le_bytes([old[2], old[3]]) }; head(t, out); let mut i = 4; let mut path = n.path.clone(); path.push((t, 0));
            for r in 0..self.rels.len() { path.last_mut().unwrap().1 = r; if let Some(l) = whole(&old[i..], path.len(), self.rels.len()) { out.extend(&old[i..i + l]); i += l; continue; }
                match self.solve(path.clone(), &n.act) { Kid::Leaf(b) => out.extend(b), Kid::Open(o) => if !self.write(&o, out, &old[i..], tick)? { return Ok(false); } } i = old.len(); }
            return Ok(true); }
        let (t, kids) = self.split(n)?; head(t, out); for k in kids { match k { Kid::Leaf(b) => out.extend(b), Kid::Open(o) => if !self.write(&o, out, &[], tick)? { return Ok(false); } } } Ok(true) }
}
/// Length of the whole tree at the start of b, or None when b ends inside it.
fn whole(b: &[u8], depth: usize, k: usize) -> Option<usize> { let mut left = vec![1usize]; let mut i = 0; while let Some(l) = left.last_mut() { if *l == 0 { left.pop(); continue; } *l -= 1; let d = depth + left.len() - 1; match b.get(i)? { 0 => i += 1 + 2 * d + 8, 1 => { i += 4; left.push(k); } _ => return None } if i > b.len() { return None; } } Some(i) }
fn head(t: tc::Turn, out: &mut Vec<u8>) { out.extend([1, t.flip as u8 * 4 + t.quarter]); out.extend(t.a.to_le_bytes()); }
/// Centre of the smallest circle, to a relative 1e-6 or so.
fn centre(p: &[P]) -> P { let mut b = ([0.0; 2], f64::MAX); let mut test = |c: P| { let r = p.iter().map(|&v| norm(sub(v, c))).fold(0.0, f64::max); if r < b.1 { b = (c, r); } };
    let far = |c: P| *p.iter().max_by(|a, b| norm(sub(**a, c)).partial_cmp(&norm(sub(**b, c))).unwrap()).unwrap(); let mut set = vec![p[0], far(p[0])]; // grow a support set by the farthest point
    for _ in 0..60 { let mut s = ([0.0; 2], f64::MAX); let mut keep = vec![]; let n = set.len(); let mut cand = |c: P, k: Vec<P>| { let r = set.iter().map(|&v| norm(sub(v, c))).fold(0.0, f64::max); if r < s.1 { s = (c, r); keep = k; } };
        for i in 0..n { for j in i + 1..n { let (a, b) = (set[i], set[j]); cand([(a[0] + b[0]) / 2.0, (a[1] + b[1]) / 2.0], vec![a, b]); for k in j + 1..n { let (u, v) = (sub(b, a), sub(set[k], a)); let d = 2.0 * cross(u, v); if d.abs() < 1e-9 * dot(u, u) { continue; } let (x, y) = (dot(u, u), dot(v, v)); cand([a[0] + (v[1] * x - u[1] * y) / d, a[1] + (u[0] * y - v[0] * x) / d], vec![a, b, set[k]]); } } }
        test(s.0); let f = far(s.0); if norm(sub(f, s.0)) <= s.1 * (1.0 + 1e-10) { break; } set = keep; set.push(f); } b.0 }
fn main() { let a: Vec<String> = std::env::args().collect(); let d = std::path::PathBuf::from(&a[1]); let goal: i128 = a[2].parse().unwrap(); let secs: f64 = a[3].parse().unwrap(); let th: usize = a[4].parse().unwrap(); std::fs::create_dir_all(&d).unwrap(); let t0 = std::time::Instant::now();
    let f = d.join("shape.txt"); let j = if f.exists() { let (p, g) = tc::parse(&std::fs::read_to_string(&f).unwrap()); assert_eq!(g, goal, "the folder is for another goal"); Job::whole(p, g) } else { let j = Job::new(&a[5..].iter().map(|p| { let q: Vec<f64> = p.split(',').map(|x| x.parse().unwrap()).collect(); [q[0], q[1]] }).collect::<Vec<_>>(), goal);
        keep(&f, format!("{goal}\n{}\n", j.ip.n.iter().zip(&j.ip.c).map(|(n, c)| format!("{} {} {c}", n[0], n[1])).collect::<Vec<_>>().join("\n")).as_bytes()); j };
    let set = format!("flips {}", flips().len() > 1); let sf = d.join("settings"); if sf.exists() { assert_eq!(std::fs::read_to_string(&sf).unwrap(), set, "the folder was begun with another NOFLIP"); } else { keep(&sf, set.as_bytes()); }
    println!("area {:.7}, {} relations, goal {}: a cover of area {:.7}", j.s.area(), j.rels.len(), j.g, j.s.area() / j.g / j.g);
    // the top, level by level, always the same
    enum Slot { Done(Vec<u8>), Branch(tc::Turn, Vec<usize>), Open(Node) } let mut sl = vec![Slot::Open(Node { path: vec![], v: 0.0, k: vec![], act: vec![] })]; let mut q = std::collections::VecDeque::from([0usize]); let pf = d.join("parts-wanted"); let want: usize = if pf.exists() { std::fs::read_to_string(&pf).unwrap().trim().parse().unwrap() } else { let w = std::env::var("PARTS").ok().map_or(400, |x| x.parse().unwrap()); keep(&pf, w.to_string().as_bytes()); w };
    while q.len() < want { let Some(i) = q.pop_front() else { break }; let Slot::Open(n) = &sl[i] else { unreachable!() }; let (t, kids) = match j.split(n) { Ok(x) => x, Err(e) => { println!("STUCK: {e}"); std::process::exit(1) } }; let mut ix = vec![]; for k in kids { ix.push(sl.len()); match k { Kid::Leaf(b) => sl.push(Slot::Done(b)), Kid::Open(o) => { q.push_back(sl.len()); sl.push(Slot::Open(o)); } } } sl[i] = Slot::Branch(t, ix); }
    let mut top = vec![]; let mut parts: Vec<Node> = vec![]; let mut st = vec![0usize]; while let Some(i) = st.pop() { match &sl[i] { Slot::Done(b) => top.extend(b), Slot::Branch(t, k) => { head(*t, &mut top); st.extend(k.iter().rev()); } Slot::Open(n) => { top.push(2); top.extend((parts.len() as u32).to_le_bytes()); parts.push(n.clone()); } } }
    let tf = d.join("top"); if tf.exists() { assert!(std::fs::read(&tf).unwrap() == top, "the top differs from the one in the folder"); } else { keep(&tf, &top); }
    let mut todo: Vec<usize> = (0..parts.len()).filter(|i| std::fs::metadata(d.join(format!("part-{i}"))).map_or(true, |m| m.len() == 0)).collect(); let had = parts.len() - todo.len(); let mut r = Rng(5); for i in (1..todo.len()).rev() { todo.swap(i, r.next() as usize % (i + 1)); } // at random, so that progress can be read off
    let every: f64 = std::env::var("SAVE").ok().map_or(60.0, |x| x.parse().unwrap()); let next = AtomicUsize::new(0); let stop = AtomicBool::new(false); let done = Mutex::new((had, 0u64)); let out = || stop.load(Ordering::Relaxed) || t0.elapsed().as_secs_f64() > secs;
    std::thread::scope(|sc| for _ in 0..th { sc.spawn(|| loop { let i = next.fetch_add(1, Ordering::Relaxed); if i >= todo.len() || out() { break; } let i = todo[i]; let half = d.join(format!("half-{i}")); let old = std::fs::read(&half).unwrap_or_default(); let mut last = std::time::Instant::now();
        let mut tick = |b: &[u8]| { let end = out(); if b.len() > old.len() && (end || last.elapsed().as_secs_f64() > every) { keep(&half, b); last = std::time::Instant::now(); } end }; let mut b = vec![]; match j.write(&parts[i], &mut b, &old, &mut tick) { Err(e) => { println!("STUCK in part {i}: {e}"); stop.store(true, Ordering::Relaxed); } Ok(false) => {}
        Ok(true) => { keep(&d.join(format!("part-{i}")), &b); let _ = std::fs::remove_file(&half); let mut g = done.lock().unwrap(); g.0 += 1; g.1 += b.len() as u64; if g.0 % 20 == 0 { println!("{:6.0}s parts {} of {}, {:.1} MB in this run", t0.elapsed().as_secs_f64(), g.0, parts.len(), g.1 as f64 / 1e6); } } } }); });
    let g = done.into_inner().unwrap(); println!("{:.0}s: {} of {} parts are written{}", t0.elapsed().as_secs_f64(), g.0, parts.len(), if g.0 == parts.len() { ". Complete" } else { "" }); }
