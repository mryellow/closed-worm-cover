//! prove <goal> <secs> <threads> <tri a b | rect | hex | x,y ..>: is every closed curve without a copy in S longer than goal? Then S/goal is a cover.
use cover::{*, pattern::*};
fn main() { let a: Vec<String> = std::env::args().collect(); let goal: f64 = a[1].parse().unwrap(); let r = std::f64::consts::FRAC_1_PI; let l = (0.25 - r * r).sqrt();
    let pts: Vec<P> = match a[4].as_str() { "tri" => { let (x, y): (f64, f64) = (a[5].parse().unwrap(), a[6].parse().unwrap()); let t = vec![[0.0, 0.0], [1.0, 0.0], [x, y]]; let k = r / 2.0 * length(&t) / (2.0 * area(&t)); t.iter().map(|p| [k * p[0], k * p[1]]).collect() }
        "rect" => vec![[0.0, 0.0], [l, 0.0], [l, r], [0.0, r]], "hex" => { let (s, t, s2) = (0.1420171, 0.1481552, 0.0617141); let t2 = t / s * s2; vec![[s, 0.0], [l, 0.0], [l, r - t2], [l - s2, r], [0.0, r], [0.0, t]] }
        _ => a[4..].iter().map(|p| { let q: Vec<f64> = p.split(',').map(|x| x.parse().unwrap()).collect(); [q[0], q[1]] }).collect() };
    let s = Shape::of_points(&pts); let t = std::time::Instant::now(); let e = prove(&s, goal, a[2].parse().unwrap(), a[3].parse().unwrap(), None); let up = s.area() / (goal * goal);
    print!("area {:.6} relations {} goal {goal}: ", s.area(), relations(&s).len());
    match e { End::Closed { leaves, nodes, depth, least } => println!("CLOSED, {leaves} leaves of {nodes} nodes, depth {depth}, least {least:.6}: a cover of area {up:.6}  ({:.1}s)", t.elapsed().as_secs_f64()),
        End::Escape(l, z, k) => println!("ESCAPE: a curve of length {z:.6} whose best scale at length 1 is {l:.6}, {} corners", k.len()), End::Out(l, o) => println!("out of time: {l} leaves closed, {o} open") } }
