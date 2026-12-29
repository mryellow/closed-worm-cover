//! spike prove <th> <width..>                      walk the whole tree, or report a placement below th
//! spike size <sharp|worst> <th> <cap> <threads> <seed> <max_secs> <width..>   estimate the tree's size
use bounds::*;
fn main() {
    let a: Vec<String> = std::env::args().collect(); let f = |i: usize| a[i].parse::<f64>().unwrap();
    let widths = |i: usize| a[i..].iter().map(|x| x.parse().unwrap()).collect::<Vec<f64>>();
    match a[1].as_str() {
        "prove" => {
            let (th, p) = (f(2), Problem::new(&widths(3))); let t = std::time::Instant::now();
            let (mut pop, mut n) = (vec![p.root(th)], 0u64);
            while !pop.is_empty() {
                n += pop.len() as u64;
                if let Some(b) = pop.iter().find(|b| p.area(&b.c) <= th) { println!("REFUSED {th}: area {:.6} at {:?} after {n} boxes", p.area(&b.c), &b.c[..p.dim]); std::process::exit(2); }
                if pop.len() > 8_000_000 || t.elapsed().as_secs() > 100 { println!("GAVE UP {th} after {n} boxes"); std::process::exit(3); }
                pop = expand_all(&p, Method::Sharp, &pop, th, 12);
            }
            println!("CLOSED {th} widths {:?}: {n} boxes, {:.2} s", widths(3), t.elapsed().as_secs_f64());
        }
        "size" => {
            let m = if a[2] == "sharp" { Method::Sharp } else { Method::WorstCase };
            let (th, cap, thr, seed) = (f(3), f(4) as usize, f(5) as usize, f(6) as u64); let p = Problem::new(&widths(8));
            let e = estimate(&p, m, th, cap, thr, seed, f(7)); let us = e.secs * thr as f64 / e.visited as f64 * 1e6;
            println!("{} th {th} cap {cap} seed {seed}: boxes {:.3e} depth {} {} visited {} {us:.2} us/box/thread -> {:.3e} thread-s = {:.3} days on 12 threads",
                a[2], e.boxes, e.depth, if e.closed { "closed" } else { "UNFINISHED" }, e.visited, e.boxes * us * 1e-6, e.boxes * us * 1e-6 / 12.0 / 86400.0);
        }
        _ => panic!("prove | size"),
    }
}
