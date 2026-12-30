//! cycle <secs> <seed> <threads> <fresh starts> [r:W ..]: arrangement, worst curve, repeat. Prints the values from below and above.
use cover::{*, save::*};
fn sig(k: &[P]) -> [f64; 3] { let w: Vec<f64> = (0..90).map(|i| { let a = i as f64 * std::f64::consts::PI / 90.0; let n = [a.cos(), a.sin()]; let d: Vec<f64> = k.iter().map(|&v| dot(n, v)).collect(); d.iter().cloned().fold(f64::MIN, f64::max) - d.iter().cloned().fold(f64::MAX, f64::min) }).collect();
    [w.iter().cloned().fold(f64::MAX, f64::min), w.iter().cloned().fold(0.0, f64::max), 2.0 * area(k).abs()] }
fn main() {
    let a: Vec<String> = std::env::args().collect(); let secs: f64 = a[1].parse().unwrap(); let seed: u64 = a[2].parse().unwrap(); let th: usize = a[3].parse().unwrap(); let fresh: usize = a[4].parse().unwrap(); let t0 = std::time::Instant::now();
    let mut ks = vec![regular(60), segment()]; for r in &a[5..] { ks.push(rect(r[2..].parse().unwrap())); } let mut idle = vec![0usize; ks.len()]; let mut pool: Vec<(Vec<f64>, u64)> = vec![]; let mut top = (9.0, vec![]); let mut round = 0;
    let sv = Save::new(&["NOFLIP"]); let mut before = 0.0; if let Some(r) = sv.read() { let (n, m) = (r[0][2] as usize, r[0][3] as usize); before = r[0][0]; round = r[0][1] as u64; top = (r[0][4], pairs(&r[1])); idle = r[2].iter().map(|&x| x as usize).collect(); ks = r[3..3 + n].iter().map(|k| pairs(k)).collect(); pool = (0..m).map(|i| (r[3 + n + 2 * i].clone(), r[4 + n + 2 * i][0] as u64)).collect(); }
    let el = || before + t0.elapsed().as_secs_f64();
    while el() < secs { let mut r = vec![vec![el(), round as f64, ks.len() as f64, pool.len() as f64, top.0], flat(&top.1), idle.iter().map(|&x| x as f64).collect()]; r.extend(ks.iter().map(|k| flat(k))); for (x, f) in &pool { r.push(x.clone()); r.push(vec![*f as f64]); } sv.write(&r); round += 1; let set = Set { k: ks.clone() }; let v = set.least(&pool, fresh, th, seed * 1000 + round); let (low, x, fl) = v[0].clone(); let same = v.iter().filter(|q| q.0 < low + 1e-7).count();
        let h = set.hull_points(&x, fl); let s = Shape::of_points(&h); let on = set.touching(&x, fl); let e = escape(&s, &ks, 60, 60, 120, th, seed * 1000 + round); let up = s.area() / e[0].0.powi(2);
        if up < top.0 { top = (up, h.clone()); }
        println!("{round:3} {:5.0}s curves {:2} touching {:2} below {low:.7} (found {same}x) scale {:.6} above {up:.7} best {:.7}", el(), ks.len(), on.len(), e[0].0, top.0);
        for (b, i) in idle.iter_mut().enumerate() { *i = if on.contains(&b) { 0 } else { *i + 1 }; }
        let mut new: Vec<Vec<P>> = vec![]; for (l, k) in &e { if *l > 1.0 - 1e-6 || new.len() == 3 { break; } let g = sig(k); if new.iter().all(|n| { let q = sig(n); (0..3).any(|i| (q[i] - g[i]).abs() > 0.01) }) { new.push(k.clone()); } }
        if new.is_empty() { println!("no curve escapes: the hull is a cover as far as the search sees"); break; }
        let keep: Vec<usize> = (0..ks.len()).filter(|&b| b < 2 || idle[b] < 6).collect(); let mut np = vec![]; let mut last = 0.0;
        for (f, x, fl) in &v { if np.len() == 10 || *f > low + 0.002 { break; } if *f - last < 1e-7 { continue; } last = *f;
            let hp = set.hull_points(x, *fl); let n = hp.len() as f64; let s = Shape::of_points(&hp); let c = s.corners(); let m = [hp[0][0], hp[0][1]]; let _ = (n, m);
            // the shape's own origin: match its corner mean with the hull's
            let cm = c.iter().fold([0.0; 2], |q, p| [q[0] + p.0[0] / c.len() as f64, q[1] + p.0[1] / c.len() as f64]); let hm = { let mut v: Vec<P> = vec![]; for q in &hp { if v.last().map_or(true, |&l| norm(sub(*q, l)) > 1e-7) { v.push(*q); } } if norm(sub(v[0], v[v.len() - 1])) <= 1e-7 { v.pop(); } let n = v.len() as f64; v.iter().fold([0.0; 2], |a, p| [a[0] + p[0] / n, a[1] + p[1] / n]) }; let o = sub(hm, cm);
            let mut y = vec![]; let mut nf = 0u64; for (i, &b) in keep.iter().enumerate() { if b > 0 { y.extend(&x[3 * b - 3..3 * b]); } nf |= (fl >> b & 1) << i; }
            for (i, k) in new.iter().enumerate() { let p = &peaks(&s, k, 120, 1e-9)[0].parts[0].1; y.extend([p.t[0] + o[0], p.t[1] + o[1], p.th / 4.0]); nf |= (p.flip as u64) << (keep.len() + i); } np.push((y, nf)); }
        pool = np; ks = keep.iter().map(|&b| ks[b].clone()).chain(new).collect(); idle = keep.iter().map(|&b| idle[b]).chain([0; 3]).take(ks.len()).collect(); }
    println!("SHAPE {:.8} {}", top.0, top.1.iter().map(|p| format!("{:.7},{:.7}", p[0], p[1])).collect::<Vec<_>>().join(" ")); sv.done();
}
