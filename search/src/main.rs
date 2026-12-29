//! search <directory> <target> <threads> <width..>: writes a certificate for the disc, the segment and rectangles of these widths.
//! Run again after a stop, it keeps the parts that are there. MARGIN is the gap left for the checker's rounding.
use search::*; use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering::Relaxed};
const MARGIN: f64 = 1e-9;
/// The least whole number of units not below a decimal in (0, 1).
fn units_up(s: &str) -> u64 { let d = s.strip_prefix("0.").expect("a decimal such as 0.1023"); let (n, q) = (d.parse::<u128>().unwrap(), 10u128.pow(d.len() as u32)); ((n * (1 << 40) + q - 1) / q) as u64 }
enum Node { Cut(usize, usize), Closed(Vec<u8>), Open(Bx) } // Cut: variable, place of the first of two halves
fn main() {
    let a: Vec<String> = std::env::args().collect(); let (dir, thr) = (std::path::Path::new(&a[1]), a[3].parse::<usize>().unwrap()); let t = std::time::Instant::now();
    let unit_a = units_up(&a[2]); let th = unit_a as f64 / UNIT + MARGIN;
    let half: Vec<u64> = a[4..].iter().map(|w| (w.parse::<f64>().unwrap() * (1u64 << 39) as f64).round() as u64).collect();
    let p = Problem::new(&half.iter().map(|&h| rectangle(h)).collect::<Vec<_>>()); let u = p.shifts(th);
    let mut head = format!("cover-certificate 1\nA {unit_a}\nsegment {}\n", u[0]); for (h, u) in half.iter().zip(&u[1..]) { head += &format!("rectangle {h} {u}\n"); }
    let old = std::fs::read_to_string(dir.join("head")).ok(); if let Some(o) = &old { assert_eq!(*o, head, "another certificate is there"); }
    std::fs::create_dir_all(dir).unwrap(); std::fs::write(dir.join("head"), &head).unwrap();
    // The top of the tree, level by level, until there are enough open boxes to share out.
    let mut nodes = vec![Node::Open(p.root(&u))]; let mut open = vec![0usize]; let boxes = AtomicU64::new(0); let mut ids = vec![];
    while !open.is_empty() && open.len() < 60_000 {
        boxes.fetch_add(open.len() as u64, Relaxed); let chunk = open.len().div_ceil(thr);
        let got: Vec<Vec<Result<Vec<u8>, usize>>> = std::thread::scope(|s| { let hs: Vec<_> = open.chunks(chunk).map(|c| { let (nodes, p) = (&nodes, &p); s.spawn(move || { let mut w = Work::default();
            c.iter().map(|&i| { let Node::Open(b) = &nodes[i] else { unreachable!() }; let (v, j) = p.bound(b, th, Defect::None, &mut w); if v > th { let mut o = vec![]; closed(&w, &mut o); Ok(o) } else { Err(j) } }).collect() }) }).collect();
            hs.into_iter().map(|h| h.join().unwrap()).collect() });
        let mut next = vec![];
        for (i, g) in std::mem::take(&mut open).into_iter().zip(got.into_iter().flatten()) { let Node::Open(b) = nodes[i] else { unreachable!() };
            nodes[i] = match g { Ok(o) => Node::Closed(o), Err(j) => { if p.quick(&b.c, &mut ids) <= th { refuse(&p, &b, th); }
                let k = nodes.len(); let [l, r] = halves(&b, j); nodes.push(Node::Open(l)); nodes.push(Node::Open(r)); next.extend([k, k + 1]); Node::Cut(j, k) } }; }
        open = next;
    }
    let (mut tree, mut parts, mut st) = (vec![], vec![], vec![0usize]);
    while let Some(i) = st.pop() { match &nodes[i] { Node::Cut(j, k) => { tree.push(*j as u8); st.push(k + 1); st.push(*k); } Node::Closed(o) => tree.extend(o), Node::Open(b) => { tree.push(0x7f); parts.push(*b); } } }
    std::fs::write(dir.join("tree"), &tree).unwrap();
    let (next, done, bytes, stop) = (AtomicUsize::new(0), AtomicUsize::new(0), AtomicU64::new(tree.len() as u64), AtomicBool::new(false)); let name = |i: usize| dir.join(format!("part-{i}"));
    std::thread::scope(|s| {
        for k in 0..thr { let (p, parts, next, done, bytes, stop, boxes, name, old) = (&p, &parts, &next, &done, &bytes, &stop, &boxes, &name, &old); let tmp = dir.with_extension(format!("tmp{k}"));
            s.spawn(move || { let (mut w, mut ids, mut out, mut st) = (Work::default(), vec![], vec![], vec![]);
            loop { let i = next.fetch_add(1, Relaxed); if i >= parts.len() || stop.load(Relaxed) { break; } let i = i * 7919 % parts.len(); // spread, so that progress is even
                if old.is_some() { if let Ok(m) = std::fs::metadata(name(i)) { bytes.fetch_add(m.len(), Relaxed); done.fetch_add(1, Relaxed); continue; } }
                out.clear(); st.push(parts[i]); let mut n = 0;
                while let Some(b) = st.pop() { n += 1; if stop.load(Relaxed) { return; }
                    let (v, j) = p.bound(&b, th, Defect::None, &mut w); if v > th { closed(&w, &mut out); continue; }
                    if p.quick(&b.c, &mut ids) <= th { stop.store(true, Relaxed); refuse(p, &b, th); }
                    out.push(j as u8); let [l, r] = halves(&b, j); st.push(r); st.push(l); }
                std::fs::write(&tmp, &out).unwrap(); std::fs::rename(&tmp, name(i)).unwrap(); boxes.fetch_add(n, Relaxed); bytes.fetch_add(out.len() as u64, Relaxed); done.fetch_add(1, Relaxed);
            } }); }
        let (parts, done, stop) = (&parts, &done, &stop); s.spawn(move || { let mut m = 1; while done.load(Relaxed) < parts.len() && !stop.load(Relaxed) { std::thread::sleep(std::time::Duration::from_millis(100));
            if t.elapsed().as_secs() >= 60 * m { m += 1; println!("  {} s: {} of {} parts", t.elapsed().as_secs(), done.load(Relaxed), parts.len()); } } });
    });
    println!("written: A = {unit_a} units, {} parts, {} boxes, {} bytes, {:.1} s", parts.len(), boxes.load(Relaxed), bytes.load(Relaxed), t.elapsed().as_secs_f64());
}
fn refuse(p: &Problem, b: &Bx, th: f64) { println!("no certificate: area {:.9} is not above {th:.9} at {:?}", p.quick(&b.c, &mut vec![]), &b.c[..p.dim]); std::process::exit(2); }
