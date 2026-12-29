//! measure <th> <cap> <threads> <seed> <shape..>: estimates of the tree and of its certificate, by sampling each level.
use bounds::*;
#[derive(Clone, Default)]
struct S { leaves: f64, bytes: f64, single: f64, polys: f64, verts: f64, max_polys: usize, max_len: usize, max_cut: [u32; NV], tight: f64 }
fn price(ids: &[Id]) -> usize { // a body's vertex is one byte, a run of consecutive disc vertices two
    let n = ids.len(); let start = (0..n).find(|&i| !(ids[i].0 == 0 && ids[(i + n - 1) % n].0 == 0 && ids[i].1 as usize == (ids[(i + n - 1) % n].1 as usize + 1) % ND)).unwrap_or(0);
    let mut b = 0; let mut prev: Option<Id> = None;
    for i in 0..n { let d = ids[(start + i) % n];
        b += if d.0 != 0 { 1 } else if prev.map_or(false, |p| p.0 == 0 && d.1 as usize == (p.1 as usize + 1) % ND) { 0 } else { 2 }; prev = Some(d); }
    b
}
fn main() {
    let a: Vec<String> = std::env::args().collect(); let th: f64 = a[1].parse().unwrap(); let (cap, thr, seed): (usize, usize, u64) = (a[2].parse().unwrap(), a[3].parse().unwrap(), a[4].parse().unwrap());
    let p = Problem::new(&a[5..].iter().map(|s| shape(s)).collect::<Vec<_>>()); let root = p.root(th); let mut g = Rng(seed);
    let (mut pop, mut w, mut boxes, mut seen, mut s) = (vec![root], 1.0f64, 0.0, 0u64, S { tight: 9.0, ..Default::default() }); let t = std::time::Instant::now();
    while !pop.is_empty() {
        boxes += w * pop.len() as f64; seen += pop.len() as u64;
        let parts: Vec<(Vec<Bx>, S)> = std::thread::scope(|sc| { let hs: Vec<_> = (0..thr).map(|k| { let (pop, p) = (&pop, &p); sc.spawn(move || {
            let (mut out, mut s, mut wk) = (vec![], S { tight: 9.0, ..Default::default() }, Work::default());
            for b in pop.iter().skip(k).step_by(thr) {
                let (v, j) = p.bound(b, th, Defect::None, &mut wk);
                if v <= th { out.extend(halves(b, j)); continue; }
                s.leaves += 1.0; s.tight = s.tight.min(v - th); assert_eq!(wk.used.iter().map(|x| x.0).sum::<u32>(), 65536);
                if wk.used.len() == 1 { s.single += 1.0; } s.max_polys = s.max_polys.max(wk.used.len()); s.bytes += 1.0;
                for &(_, k) in &wk.used { let l = &wk.polys[k]; s.polys += 1.0; s.verts += l.iter().filter(|d| d.0 != 0).count() as f64; s.max_len = s.max_len.max(l.len()); s.bytes += 3.0 + price(l) as f64; }
                for i in 0..p.dim { s.max_cut[i] = s.max_cut[i].max((root.h[i] / b.h[i]).log2().round() as u32); }
            } (out, s) }) }).collect(); hs.into_iter().map(|h| h.join().unwrap()).collect() });
        pop = vec![];
        for (o, q) in parts { pop.extend(o); s.leaves += w * q.leaves; s.bytes += w * q.bytes; s.single += w * q.single; s.polys += w * q.polys; s.verts += w * q.verts;
            s.max_polys = s.max_polys.max(q.max_polys); s.max_len = s.max_len.max(q.max_len); s.tight = s.tight.min(q.tight); for i in 0..NV { s.max_cut[i] = s.max_cut[i].max(q.max_cut[i]); } }
        if pop.len() > cap { w *= pop.len() as f64 / cap as f64; for i in 0..cap { let j = i + (g.next() % (pop.len() - i) as u64) as usize; pop.swap(i, j); } pop.truncate(cap); }
    }
    println!("th {th} seed {seed} quant {} quarter {:?} {}: boxes {boxes:.4e} (visited {seen}, {:.0} s), certificate {:.3} GB, per closed box {:.1} bytes, {:.2} polygons (most {}), {:.1} body vertices each, one polygon {:.1}%, longest list {}, halvings {:?}, least margin {:.1e}",
        p.quant, p.quarter, a[5..].join(" "), t.elapsed().as_secs_f64(), (s.bytes + boxes - s.leaves) / 1e9, s.bytes / s.leaves, s.polys / s.leaves, s.max_polys, s.verts / s.polys, 100.0 * s.single / s.leaves, s.max_len, &s.max_cut[..p.dim], s.tight);
}
