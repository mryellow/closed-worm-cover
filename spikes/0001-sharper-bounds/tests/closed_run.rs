//! C5: the boxes the real run closed, and everything outside its starting box, against the independent area.
use bounds::*;
const TH: f64 = 0.1011;

#[test] fn c5_every_closed_box_holds() {
    let p = Problem::new(&[0.1421, 0.2212]); let mut pop = vec![p.root(TH)];
    let (mut leaves, mut least, mut volume) = (0u64, f64::INFINITY, 0.0f64);
    let vol = |b: &Bx| (0..p.dim).map(|i| b.h[i]).product::<f64>(); let whole = vol(&pop[0]);
    while !pop.is_empty() {
        let next = std::sync::atomic::AtomicUsize::new(0);
        let parts: Vec<_> = std::thread::scope(|s| { let hs: Vec<_> = (0..12u64).map(|_| s.spawn(|| {
            let (mut kids, mut n, mut lo, mut v, mut w) = (vec![], 0u64, f64::INFINITY, 0.0, Work::default());
            loop { let i = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed); if i >= pop.len() { break; } let b = &pop[i];
                if let Some(k) = visit(&p, Method::Sharp, b, TH, &mut w) { kids.extend(halves(b, k)); continue; }
                n += 1; v += vol(b); let mut g = Rng(i as u64 * 31 + 5);
                for t in 0..16 { let mut z = b.c; for j in 0..p.dim { let u = 2.0 * g.f() - 1.0; z[j] += b.h[j] * if t < 8 { u } else { u.signum() }; } lo = lo.min(p.area(&z)); }
            } (kids, n, lo, v) })).collect(); hs.into_iter().map(|h| h.join().unwrap()).collect() });
        pop = vec![];
        for (k, n, lo, v) in parts { pop.extend(k); leaves += n; least = least.min(lo); volume += v; }
    }
    println!("{leaves} closed boxes, 16 placements each, least area {least:.6}, share of the starting box covered {:.12}", volume / whole);
    assert!(least > TH && (volume / whole - 1.0).abs() < 1e-9 && leaves > 100_000);
}

#[test] fn c5_nothing_outside_the_starting_box() {
    let p = Problem::new(&[0.1421, 0.2212]); let r = p.root(TH); let mut g = Rng(9); let mut least = f64::INFINITY;
    for n in 0..200_000 { // one body just outside its range, the others anywhere, centred half the time
        let b = 1 + n % 3; let v = vars(b); let mut z = r.c;
        for i in 0..p.dim { z[i] = if n % 2 == 0 && i != 4 && i != 7 { 0.0 } else { r.c[i] + r.h[i] * (2.0 * g.f() - 1.0) }; }
        let a = 6.283185307 * g.f(); let u = if b == 1 { 2.0 * r.h[0] } else { r.h[v[0]] };
        z[v[0]] = u * a.cos(); z[v[1]] = u * a.sin(); least = least.min(p.area(&z));
    }
    println!("least area with a body at its range's edge: {least:.6}"); assert!(least > TH);
}
