//! Writes ../trace.js for the animation: the boxes of two searches over one slice of the placements.
//! The slice: the square slides up and down and turns. The other nine numbers stay at the tightest arrangement
//! that spikes/0002-better-shapes found (the same numbers as docs/images/geometry.py).
//! Floating point: a picture of the search, not a proof. FAULT=lift, FAULT=slope or FAULT=gap must make it stop.
use search::*;
use std::fmt::Write;

const Z: [f64; 11] = [0.06914651955848693, 0.04249003825634182, 0.032084769263840365, -0.015037947287552362, 1.8242905561785068,
    0.005487077840974933, -0.004238958808522699, 1.7476877598905227, 0.01111795335733027, 0.0006182162417487818, 2.480074541716163];
const TARGET: f64 = 0.1023;
const I: usize = 9; const J: usize = 10; // the square's height and its angle
const WI: f64 = 0.06; const WJ: f64 = 0.4;

/// One box: the lid is v + g·δ (sharp), or v − g·|δ| (fixed slopes). state: 0 cut in two, 1 closed, 2 closed by an average.
struct Seen { b: Bx, v: f64, g: (f64, f64), state: u8, kids: usize }

fn main() {
    let fault = std::env::var("FAULT").unwrap_or_default();
    let shapes: Vec<_> = [0.1168f64, 0.1777, 0.25].iter().map(|w| rectangle((w * (1u64 << 39) as f64).round() as u64)).collect();
    let p = Problem::new(&shapes); let th = TARGET + 1e-9;
    let mut z = [0.0; NV]; z[..11].copy_from_slice(&Z);
    let at = |x: f64, y: f64| { let mut q = z; q[I] += x; q[J] += y; p.area(&q) };
    let mut root = Bx { c: z, h: [0.0; NV] }; root.h[I] = WI; root.h[J] = WJ;

    // The steepest slope of the area on the slice, by differences on a grid, rounded up. No smaller fixed slope would do.
    let n = 800; let grid: Vec<Vec<f64>> = (0..=n).map(|a| (0..=n).map(|c| at(WI * (2.0 * a as f64 / n as f64 - 1.0), WJ * (2.0 * c as f64 / n as f64 - 1.0))).collect()).collect();
    let (mut s, mut t) = (0.0f64, 0.0f64);
    for a in 0..=n { for c in 0..=n {
        if a < n { s = s.max((grid[a + 1][c] - grid[a][c]).abs() / (2.0 * WI / n as f64)); }
        if c < n { t = t.max((grid[a][c + 1] - grid[a][c]).abs() / (2.0 * WJ / n as f64)); }
    } }
    let up = |x: f64| (x * 1000.0).ceil() / 1000.0; let mut fixed = (up(s), up(t));
    if fault == "slope" { fixed = (fixed.0 / 2.0, fixed.1 / 2.0); }

    let mut hero = None;
    let mut walk = |sharp: bool| {
        let mut out: Vec<Seen> = vec![Seen { b: root, v: 0.0, g: (0.0, 0.0), state: 0, kids: 0 }]; let mut w = Work::default(); let mut k = 0;
        while k < out.len() { // level by level, since new boxes go to the end
            let b = out[k].b; let split;
            let (v, g, state) = if sharp {
                let (v, j) = p.bound(&b, th, Defect::None, &mut w); split = j;
                if v > th {
                    let mut m = (0.0, 0.0, 0.0);
                    for &(l, c) in &w.used { let (l, c) = (l as f64 / 65536.0, &w.cuts[c]); m.0 += l * (c.a - c.rem); m.1 += l * c.g[I]; m.2 += l * c.g[J]; }
                    if w.used.len() == 2 && (b.c[I] - z[I] - 0.0075).abs() < 1e-9 && (b.c[J] - z[J] - 0.025).abs() < 1e-9 {
                        hero = Some((k, w.used.iter().map(|&(l, c)| { let q = &w.cuts[c]; (l as f64 / 65536.0, q.a - q.rem, q.g[I], q.g[J], w.polys[c].clone()) }).collect::<Vec<_>>()));
                    }
                    (m.0, (m.1, m.2), if w.used.len() > 1 { 2 } else { 1 })
                } else {
                    let low = |c: &Cut| c.a - c.rem - c.g[I].abs() * b.h[I] - c.g[J].abs() * b.h[J];
                    let c = w.cuts.iter().max_by(|x, y| low(x).partial_cmp(&low(y)).unwrap()).expect("a polygon");
                    (c.a - c.rem, (c.g[I], c.g[J]), 0)
                }
            } else {
                let a = p.area(&b.c); let (x, y) = (fixed.0 * b.h[I], fixed.1 * b.h[J]); split = if x >= y { I } else { J };
                (a, fixed, (a - x - y > th) as u8)
            };
            let kids = if state == 0 { let h = halves(&b, split); let at = out.len(); for b in h { out.push(Seen { b, v: 0.0, g: (0.0, 0.0), state: 0, kids: 0 }); } at } else { 0 };
            let e = &mut out[k]; (e.v, e.g, e.state, e.kids) = (v, g, state, kids); k += 1;
        }
        out
    };
    let (ours, old) = (walk(true), walk(false)); let hero = hero.expect("the box where two polygons are averaged");

    // Checks: no lid is above the area at 121 places of its box; closed boxes are above the target and fill the slice.
    let mut compared = 0;
    for (sharp, list) in [(true, &ours), (false, &old)] {
        let mut filled = 0.0;
        for (k, e) in list.iter().enumerate() {
            let (hx, hy) = (e.b.h[I], e.b.h[J]); let mut low = f64::INFINITY;
            for a in -5..=5 { for c in -5..=5 {
                let (x, y) = (hx * a as f64 / 5.0, hy * c as f64 / 5.0);
                let mut lid = e.v + if sharp { e.g.0 * x + e.g.1 * y } else { -e.g.0 * x.abs() - e.g.1 * y.abs() };
                if fault == "lift" { lid += 1e-4; }
                let area = at(e.b.c[I] - z[I] + x, e.b.c[J] - z[J] + y);
                assert!(lid <= area + 1e-10, "lid {k} is {:.3e} above the area (sharp: {sharp})", lid - area);
                low = low.min(lid); compared += 1;
            } }
            assert_eq!(low > TARGET, e.state > 0, "box {k} (sharp: {sharp})");
            if e.state > 0 && !(fault == "gap" && k == 40) { filled += 4.0 * hx * hy; }
        }
        assert!((filled / (4.0 * WI * WJ) - 1.0).abs() < 1e-12, "the closed boxes fill {filled} of the slice");
    }
    assert_eq!(compared, 121 * (ours.len() + old.len()));

    let mut o = String::from("// Written by docs/animation/trace. Do not edit.\n// box: [centre up, centre turn, half up, half turn, lid at the centre, slope up, slope turn, state, first child, area at the centre]\n");
    write!(o, "const TRACE = {{\"target\": {TARGET}, \"z\": {Z:?}, \"range\": [{WI}, {WJ}], \"widths\": [0.1168, 0.1777, 0.25], \"slopes\": [{}, {}],\n", fixed.0, fixed.1).unwrap();
    for (name, list) in [("ours", &ours), ("fixed", &old)] {
        write!(o, "\"{name}\": [\n").unwrap();
        for e in list { write!(o, "[{:.7},{:.7},{:.7},{:.7},{:.8},{:.6},{:.6},{},{},{:.9}],\n", e.b.c[I] - z[I], e.b.c[J] - z[J], e.b.h[I], e.b.h[J], e.v, e.g.0, e.g.1, e.state, e.kids, p.area(&e.b.c)).unwrap(); }
        o.push_str("],\n");
    }
    write!(o, "\"hero\": {{\"box\": {}, \"polygons\": [\n", hero.0).unwrap();
    for (l, v, a, b, ids) in &hero.1 { write!(o, "{{\"weight\": {l}, \"v\": {v:.9}, \"g\": [{a:.8}, {b:.8}], \"ids\": {:?}}},\n", ids.iter().map(|i| [i.0, i.1]).collect::<Vec<_>>()).unwrap(); }
    o.push_str("]}};\n");
    if fault.is_empty() { std::fs::write(concat!(env!("CARGO_MANIFEST_DIR"), "/../trace.js"), &o).unwrap(); }
    let count = |l: &[Seen], s: u8| l.iter().filter(|e| e.state == s).count();
    println!("ours {} boxes ({} closed by one polygon, {} by an average); fixed slopes {:?}: {} boxes ({} closed); {compared} heights compared; {} bytes",
        ours.len(), count(&ours, 1), count(&ours, 2), fixed, old.len(), count(&old, 1), o.len());
}
