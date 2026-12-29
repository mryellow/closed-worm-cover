use bounds::*;

fn problem(seed: u64) -> Problem { // rectangles, a triangle, a trapezoid and a pentagon, in sets of two and three
    let s = ["r:0.1421", "m:0,0.3,0.8,0", "m:0,0.3,0.7,0.1", "m:0,0.2,0.3,0.4,0.9,0", "r:0.2212"]; let i = seed as usize;
    Problem::new(&(0..2 + i % 2).map(|k| shape(s[(i + 2 * k) % 5])).collect::<Vec<_>>())
}

/// Worst excess of a bound over the true area at placements inside its box, over many random boxes. Sound means <= 0.
/// Second value: the least turn of any followed polygon at those placements. The winding check promises > 0.
fn worst(d: Defect, seeds: std::ops::Range<u64>) -> (f64, f64) {
    std::thread::scope(|s| seeds.map(|seed| s.spawn(move || {
        let p = problem(seed); let mut g = Rng(seed * 7717 + 1); let mut w = Work { keep_all: true, ..Default::default() };
        let root = p.root(0.1005); let mut worst = f64::NEG_INFINITY; let mut compared = 0u64; let mut turn = f64::INFINITY;
        for _ in 0..1200 {
            let mut b = root; let shrink = 0.02 + 0.6 * g.f();
            for i in 0..p.dim {
                let hw = root.h[i] * 10f64.powf(-3.0 * g.f());
                b.c[i] = if is_angle(i) { 6.3 * g.f() } else { (2.0 * g.f() - 1.0) * 0.25 * shrink };
                b.h[i] = hw.min(0.5);
            }
            p.bound(&b, 1.0, d, &mut w); // 1.0 is never reached, so every polygon is built
            let mut zs: Vec<[f64; NV]> = vec![b.c];
            for _ in 0..24 { let mut z = b.c; for i in 0..p.dim { z[i] += b.h[i] * (2.0 * g.f() - 1.0); } zs.push(z); }
            for _ in 0..24 { let mut z = b.c; for i in 0..p.dim { z[i] += b.h[i] * if g.f() < 0.5 { 1.0 } else { -1.0 }; } zs.push(z); }
            for c in &w.cuts { let mut z = b.c; for i in 0..p.dim { z[i] -= b.h[i] * c.g[i].signum(); } zs.push(z); }
            assert_eq!(w.polys.len(), w.cuts.len());
            for ids in &w.polys { for z in &zs { turn = turn.min(p.least_turn(ids, z)); } }
            let vals: Vec<f64> = zs.iter().map(|z| p.area(z)).collect();
            for c in &w.cuts { for (z, v) in zs.iter().zip(&vals) { // each polygon alone, at the placement, is the sharpest test
                let lin: f64 = (0..p.dim).map(|i| c.g[i] * (z[i] - b.c[i])).sum();
                worst = worst.max(c.a + lin - c.rem - v); compared += 1;
            } }
        }
        assert!(compared > 100_000, "the test compared only {compared} bounds");
        (worst, turn)
    })).collect::<Vec<_>>().into_iter().map(|h| h.join().unwrap()).fold((f64::NEG_INFINITY, f64::INFINITY), |a, b| (a.0.max(b.0), a.1.min(b.1))))
}
fn worst_excess(d: Defect, s: std::ops::Range<u64>) -> f64 { worst(d, s).0 }

#[test] fn c1_no_bound_exceeds_the_area() { let (e, turn) = worst(Defect::None, 0..12); println!("worst excess {e:.3e}, least turn {turn:.3e}"); assert!(e <= 1e-12 && turn > 0.0, "{e} {turn}"); }
#[test] fn c4_dropping_the_second_order_is_caught() { assert!(worst_excess(Defect::NoSecondOrder, 0..3) > 1e-6); }
#[test] fn c4_dropping_the_rest_is_caught() { assert!(worst_excess(Defect::NoThirdOrder, 0..12) > 1e-9); }
#[test] fn c4_dropping_the_winding_check_is_caught() { let (e, turn) = worst(Defect::NoWindingCheck, 0..3); println!("without the winding check: excess {e:.3e}, least turn {turn:.3e}"); assert!(turn < -1e-6); }
#[test] fn c4_halving_the_slope_is_caught() { assert!(worst_excess(Defect::HalfSlope, 0..3) > 1e-6); }

#[test] fn hull_agrees_with_the_independent_area() {
    let p = problem(1); let mut g = Rng(3); let mut w = Work { keep_all: true, ..Default::default() };
    for _ in 0..20000 {
        let mut b = p.root(0.1005); for i in 0..p.dim { b.c[i] += b.h[i] * (2.0 * g.f() - 1.0); b.h[i] = 0.0; }
        p.bound(&b, 1.0, Defect::None, &mut w);
        let a = w.cuts.iter().map(|c| c.a).fold(0.0, f64::max);
        assert!((a - p.area(&b.c)).abs() < 1e-12, "{a} {}", p.area(&b.c));
    }
}
