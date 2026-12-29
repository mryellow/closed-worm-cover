//! spike prove <th> <shape..>                      walk the whole tree, or report a placement below th
//! spike walk <th> <threads> <shape..>             the same for large trees; RECORD=file keeps finished parts, LIMIT=secs pauses;
//!                                                 LOWER=t splits the parts the record lacks and closes them at
//!                                                 t <= th, with their own record in RECORD2; EST=cap,seed only estimates their size
//! spike size <sharp|worst> <th> <cap> <threads> <seed> <max_secs> <shape..>   estimate the tree's size
//! spike low <seed> <z1,z2,..> <shape..>            lower the area from a given placement: an upper estimate of the least
use bounds::*;
fn main() {
    let a: Vec<String> = std::env::args().collect(); let f = |i: usize| a[i].parse::<f64>().unwrap();
    let shapes = |i: usize| a[i..].iter().map(|x| shape(x)).collect::<Vec<_>>(); let cap_s: u64 = std::env::var("SECS").ok().and_then(|x| x.parse().ok()).unwrap_or(100);
    match a[1].as_str() {
        "prove" => {
            let (th, p) = (f(2), Problem::new(&shapes(3))); let t = std::time::Instant::now();
            let (mut pop, mut n) = (vec![p.root(th)], 0u64);
            while !pop.is_empty() {
                n += pop.len() as u64;
                if let Some(b) = pop.iter().find(|b| p.area(&b.c) <= th) { println!("REFUSED {th}: area {:.6} at {:?} after {n} boxes", p.area(&b.c), &b.c[..p.dim]); std::process::exit(2); }
                if pop.len() > 8_000_000 || t.elapsed().as_secs() > cap_s { println!("GAVE UP {th} after {n} boxes"); std::process::exit(3); }
                pop = expand_all(&p, Method::Sharp, &pop, th, 12);
            }
            println!("CLOSED {th} {}: {n} boxes, {:.2} s", a[3..].join(" "), t.elapsed().as_secs_f64());
        }
        "walk" => { // as prove, but each thread goes depth first, so memory stays flat; a line of progress each minute
            use std::sync::{atomic::{AtomicU64, AtomicUsize, AtomicBool, Ordering::Relaxed}, Mutex};
            let (th, thr, p) = (f(2), f(3) as usize, Problem::new(&shapes(4))); let t = std::time::Instant::now();
            let whole: f64 = { let r = p.root(th); (0..p.dim).map(|i| r.h[i]).product() };
            let (mut pop, mut n0) = (vec![p.root(th)], 0u64); let mut early = 0.0;
            while !pop.is_empty() && pop.len() < 60_000 { n0 += pop.len() as u64; pop = expand_all(&p, Method::Sharp, &pop, th, thr); }
            let vol = |b: &Bx| (0..p.dim).map(|i| b.h[i]).product::<f64>() / whole; early += 1.0 - pop.iter().map(vol).sum::<f64>();
            // The same parts in the same order every time, so that a stopped walk can go on from its record of finished parts.
            pop.sort_by(|a, b| (a.c, a.h).partial_cmp(&(b.c, b.h)).unwrap());
            let limit: u64 = std::env::var("LIMIT").ok().and_then(|x| x.parse().ok()).unwrap_or(u64::MAX);
            let head = format!("walk {th} {} floor {} reach {} parts {} disc {ND}", a[4..].join(" "), p.floor, p.reach, pop.len());
            type Log = Option<std::sync::Mutex<std::fs::File>>;
            let open = |key: &str, head: &str, len: usize| -> (Vec<bool>, u64, f64, usize, Log) {
                let mut old = vec![false; len]; let (mut k0, mut v0, mut m0) = (0u64, 0.0f64, 0usize);
                let log = std::env::var(key).ok().map(|path| {
                    let was = std::fs::read_to_string(&path).unwrap_or_default();
                    if !was.is_empty() { assert_eq!(was.lines().next().unwrap(), head, "the record is of another walk"); }
                    for l in was.lines().skip(1) { let c: Vec<&str> = l.split(' ').collect(); if c.len() != 4 || c[3] != "." { continue; } // a torn line
                        let i: usize = c[0].parse().unwrap(); if old[i] { continue; } old[i] = true; m0 += 1; k0 += c[1].parse::<u64>().unwrap(); v0 += c[2].parse::<f64>().unwrap(); }
                    use std::io::Write; let mut f = std::fs::OpenOptions::new().create(true).append(true).open(&path).unwrap();
                    if was.is_empty() { writeln!(f, "{head}").unwrap(); } else { writeln!(f).unwrap(); println!("  going on from {m0} finished parts"); }
                    Mutex::new(f) });
                (old, k0, v0, m0, log) };
            let (mut old, mut k0, mut v0, mut m0, mut log) = open("RECORD", &head, pop.len()); let mut at = th;
            if let Some(low) = std::env::var("LOWER").ok().map(|x| x.parse::<f64>().unwrap()) {
                // A box closed at th is closed at any lower target too, so the record still counts. The rest is split further.
                assert!(low <= th); at = low; n0 += k0; early += v0;
                pop = (0..pop.len()).filter(|&i| !old[i]).map(|i| pop[i]).collect(); let (left, v) = (pop.len(), pop.iter().map(vol).sum::<f64>());
                if let Ok(e) = std::env::var("EST") { let (cap, seed) = e.split_once(',').unwrap();
                    let e = estimate_from(&p, Method::Sharp, pop, at, cap.parse().unwrap(), thr, seed.parse().unwrap(), 50.0);
                    println!("the {left} parts at {at}: {:.3e} boxes, depth {} {}, {} visited, {:.1} s, so {:.0} thread-s", e.boxes, e.depth, if e.closed { "closed" } else { "UNFINISHED" }, e.visited, e.secs, e.secs * thr as f64 * e.boxes / e.visited as f64); return; }
                while !pop.is_empty() && pop.len() < 60_000 { n0 += pop.len() as u64; pop = expand_all(&p, Method::Sharp, &pop, at, thr); }
                early += v - pop.iter().map(vol).sum::<f64>(); pop.sort_by(|a, b| (a.c, a.h).partial_cmp(&(b.c, b.h)).unwrap());
                println!("  the {left} parts left split into {}", pop.len());
                (old, k0, v0, m0, log) = open("RECORD2", &format!("{head} then {at} parts {}", pop.len()), pop.len());
            }
            n0 += k0; early += v0; let finished = AtomicUsize::new(m0);
            let mut g = Rng(1); let mut order: Vec<usize> = (0..pop.len()).collect(); for i in (1..pop.len()).rev() { order.swap(i, (g.next() % (i as u64 + 1)) as usize); } // so that progress is even
            let (next, n, bad, done) = (AtomicUsize::new(0), AtomicU64::new(n0), AtomicBool::new(false), Mutex::new(early));
            std::thread::scope(|s| { for _ in 0..thr { s.spawn(|| { let mut w = Work::default(); let mut ids = vec![]; let mut st: Vec<Bx> = vec![];
                loop { let i = next.fetch_add(1, Relaxed); if i >= pop.len() || bad.load(Relaxed) || t.elapsed().as_secs() >= limit { break; }
                    let i = order[i]; if old[i] { continue; }
                    st.push(pop[i]); let (mut k, mut v) = (0, 0.0);
                    while let Some(b) = st.pop() { k += 1;
                        // Beside a refused placement a part need not end, so these are looked at inside it too.
                        if bad.load(Relaxed) || (k % 4096 == 0 && t.elapsed().as_secs() >= limit) { return; }
                        match visit(&p, Method::Sharp, &b, at, &mut w) { None => v += vol(&b), Some(j) => {
                            if p.quick(&b.c, &mut ids) <= at { if !bad.swap(true, Relaxed) { println!("REFUSED {at}: area {:.9} at {:?}", p.area(&b.c), &b.c[..p.dim]); } return; }
                            if st.len() > 2000 { println!("STUCK at {:?}", b.c); bad.store(true, Relaxed); return; }
                            st.extend(halves(&b, j)); } } }
                    n.fetch_add(k, Relaxed); *done.lock().unwrap() += v; finished.fetch_add(1, Relaxed);
                    if let Some(f) = &log { use std::io::Write; f.lock().unwrap().write_all(format!("{i} {k} {v:e} .\n").as_bytes()).unwrap(); }
                } }); }
                s.spawn(|| { let mut m = 1; while next.load(Relaxed) < pop.len() && !bad.load(Relaxed) && t.elapsed().as_secs() < limit { std::thread::sleep(std::time::Duration::from_millis(200));
                    if t.elapsed().as_secs() >= 60 * m { m += 1; println!("  {:.0} s: {} of {} parts, {} boxes", t.elapsed().as_secs_f64(), finished.load(Relaxed), pop.len(), n.load(Relaxed)); } } });
            });
            if bad.load(Relaxed) { std::process::exit(2); }
            if finished.load(Relaxed) < pop.len() { println!("PAUSED {at}: {} of {} parts, {} boxes", finished.load(Relaxed), pop.len(), n.load(Relaxed)); std::process::exit(4); }
            let c = *done.lock().unwrap(); if (c - 1.0).abs() > 1e-11 { println!("GAP {at}: only {c:.12} of the starting box covered"); std::process::exit(5); }
            println!("CLOSED {at} {}: {} boxes, last run {:.1} s on {thr} threads, share of the starting box covered {:.12}", a[4..].join(" "), n.load(Relaxed), t.elapsed().as_secs_f64(), done.lock().unwrap());
        }
        "low" => {
            let p = Problem::new(&shapes(4)); let mut x = [0.0; NV]; for (i, v) in a[3].split(',').enumerate() { x[i] = v.trim().parse().unwrap(); }
            let (mut g, mut ids) = (Rng(f(2) as u64), vec![]); let first = p.area(&x); let mut best = p.quick(&x, &mut ids);
            for _ in 0..20 { let mut s = 0.01; while s > 1e-10 { let mut y = x; let one = g.f() < 0.3; let j = (g.next() % p.dim as u64) as usize;
                for i in 0..p.dim { if !one || i == j { y[i] += s * (2.0 * g.f() - 1.0) * if is_angle(i) { 1.0 } else { 0.2 }; } }
                let v = p.quick(&y, &mut ids); if v < best { best = v; x = y; s *= 1.5; } else { s *= 0.995; } } }
            println!("least {:.9} from {first:.9} at {:?}", p.area(&x), &x[..p.dim]);
        }
        "size" => {
            let m = if a[2] == "sharp" { Method::Sharp } else { Method::WorstCase };
            let (th, cap, thr, seed) = (f(3), f(4) as usize, f(5) as usize, f(6) as u64); let p = Problem::new(&shapes(8));
            let e = estimate(&p, m, th, cap, thr, seed, f(7)); let us = e.secs * thr as f64 / e.visited as f64 * 1e6;
            println!("{} th {th} cap {cap} seed {seed}: boxes {:.3e} depth {} {} visited {} {us:.2} us/box/thread -> {:.3e} thread-s = {:.3} days on 12 threads",
                a[2], e.boxes, e.depth, if e.closed { "closed" } else { "UNFINISHED" }, e.visited, e.boxes * us * 1e-6, e.boxes * us * 1e-6 / 12.0 / 86400.0);
        }
        _ => panic!("prove | walk | low | size"),
    }
}
