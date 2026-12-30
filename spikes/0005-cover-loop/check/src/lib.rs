//! Checks, in whole numbers, a tree that shows a polygon S to hold a congruent copy of every closed curve of length `goal`.
//!
//! S = { x : n_j . x <= c_j / 2^20 }, with whole n_j and c_j. A relation is a minimal sum mu_j n_j = 0 with whole mu_j > 0, over two or three normals.
//! (1) At a fixed turn and flip, no shift puts a curve K in S exactly when some relation has sum mu_j h_K(n_j') > sum mu_j c_j / 2^20, where h_K is the
//!     support function and n_j' the normal turned into K's frame (Farkas, with Caratheodory for the size of a relation).
//! (2) If that happens for relations at some turns, with weights w >= 0, the vectors w mu_j n_j', by angle and turned a quarter, are the edges of a convex
//!     polygon P, and sum w mu_j h_K(n_j') = 2 V(K, P) <= R length(K), with R the radius of any circle around P.
//! A branch names a turn and has one child for each relation, a leaf gives weights, so every K that fits nowhere is longer than `goal`.
//! If no branch names a flip, turns and shifts are enough: the copies need no flip.
pub type V = [i128; 2];
/// Turns are quarter turns times (N^2 - a^2, 2 a N) / (N^2 + a^2).
pub const N: i128 = 4096;
pub const UNIT: u32 = 20;
#[derive(Clone, Debug)] pub struct Poly { pub n: Vec<V>, pub c: Vec<i128> }
#[derive(Clone, Debug)] pub struct Relation { pub e: Vec<usize>, pub mu: Vec<i128>, pub c: i128 }
#[derive(Clone, Copy, Debug, PartialEq)] pub struct Turn { pub flip: bool, pub quarter: u8, pub a: i16 }
pub fn cross(a: V, b: V) -> i128 { a[0] * b[1] - a[1] * b[0] }
pub fn dot(a: V, b: V) -> i128 { a[0] * b[0] + a[1] * b[1] }
pub fn relations(s: &Poly) -> Vec<Relation> { let m = s.n.len(); let mut o = vec![];
    for i in 0..m { for j in i + 1..m {
        if cross(s.n[i], s.n[j]) == 0 && dot(s.n[i], s.n[j]) < 0 { let k = if s.n[i][0] != 0 { 0 } else { 1 }; let mu = vec![s.n[j][k].abs(), s.n[i][k].abs()]; let c = mu[0] * s.c[i] + mu[1] * s.c[j]; o.push(Relation { e: vec![i, j], mu, c }); }
        for k in j + 1..m { let mu = vec![cross(s.n[j], s.n[k]), cross(s.n[k], s.n[i]), cross(s.n[i], s.n[j])]; let neg = mu.iter().all(|&x| x < 0);
            if neg || mu.iter().all(|&x| x > 0) { let mu: Vec<i128> = mu.iter().map(|x| x.abs()).collect(); let c = mu[0] * s.c[i] + mu[1] * s.c[j] + mu[2] * s.c[k]; o.push(Relation { e: vec![i, j, k], mu, c }); } } } }
    o }
/// The normal in the curve's frame, times N^2 + a^2: the turn undone, then the flip (y to -y) undone.
pub fn turned(n: V, t: Turn) -> V { let a = t.a as i128; let (c, s) = (N * N - a * a, 2 * a * N); let (c, s) = match t.quarter { 0 => (c, s), 1 => (-s, c), 2 => (-c, -s), 3 => (s, -c), _ => panic!("quarter") };
    let v = [c * n[0] + s * n[1], c * n[1] - s * n[0]]; if t.flip { [v[0], -v[1]] } else { v } }
/// Orders vectors by angle from the positive x axis.
fn half(v: V) -> u8 { if v[1] > 0 || (v[1] == 0 && v[0] > 0) { 0 } else { 1 } }
fn by_angle(a: &V, b: &V) -> std::cmp::Ordering { half(*a).cmp(&half(*b)).then_with(|| 0.cmp(&cross(*a, *b))) }
/// P's corners, without the quarter turn, which changes no distance, and the forced sum, in units of 2^-20.
pub fn polygon(s: &Poly, rel: &[Relation], path: &[(Turn, usize)], w: &[u16]) -> (Vec<V>, i128) {
    assert_eq!(path.len(), w.len()); let mut e: Vec<(V, i128)> = vec![]; let mut sum = 0i128;
    for (&(t, r), &w) in path.iter().zip(w) { if w == 0 { continue; } let (w, r) = (w as i128, &rel[r]); let a = t.a as i128; sum += w * (N * N + a * a) * r.c; for (&j, &m) in r.e.iter().zip(&r.mu) { e.push((turned(s.n[j], t), w * m)); } }
    e.sort_by(|a, b| by_angle(&a.0, &b.0)); let mut p = [0, 0]; let out = e.iter().map(|(v, l)| { p = [p[0] + l * v[0], p[1] + l * v[1]]; p }).collect(); assert_eq!(p, [0, 0], "the edges do not close"); (out, sum) }
fn root_up(x: i128) -> i128 { let mut r = (x as f64).sqrt() as i128; while r * r < x { r += 1; } while r > 0 && (r - 1) * (r - 1) >= x { r -= 1; } r }
/// The bits dropped, so that corners have at most 40.
pub fn shift(p: &[V]) -> u32 { let m = p.iter().flatten().map(|x| x.unsigned_abs()).max().unwrap_or(0); (128 - m.leading_zeros()).saturating_sub(40) }
/// Is sum / 2^20 >= goal / 10000 * R, with R about the centre z, given in units of 2^(shift + 10)?
pub fn leaf(s: &Poly, rel: &[Relation], path: &[(Turn, usize)], w: &[u16], z: [i32; 2], goal: i128) -> bool {
    if w.iter().all(|&x| x == 0) { return false; } let (p, sum) = polygon(s, rel, path, w); if sum <= 0 { return false; } let k = shift(&p); let z = [(z[0] as i128) << 10, (z[1] as i128) << 10]; let mut far = 0;
    for v in &p { let d: [i128; 2] = std::array::from_fn(|x| ((v[x] >> k) - z[x]).abs() + 1); far = far.max(d[0] * d[0] + d[1] * d[1]); } // the dropped bits are less than 1
    (sum >> k) * 10000 >= (goal * root_up(far)) << UNIT }
#[derive(Default, Debug)] pub struct Count { pub leaves: u64, pub branches: u64, pub flips: u64, pub depth: usize }
/// Reads trees: 0 = leaf (a u16 for each step of the path, then two i32), 1 = branch (flip * 4 + quarter, then an i16), 2 = another file (a u32). Little endian.
pub struct Reader<'a> { pub s: &'a Poly, pub rel: &'a [Relation], pub goal: i128 }
impl Reader<'_> {
    /// Checks one tree under a path, and calls `part` with the path of each other file. Uses no recursion.
    pub fn read(&self, b: &[u8], path: &[(Turn, usize)], part: &mut dyn FnMut(u32, &[(Turn, usize)])) -> Result<Count, String> {
        let mut i = 0; let mut path = path.to_vec(); let base = path.len(); let mut c = Count::default(); let mut done = false;
        let mut take = |n: usize| -> Result<&[u8], String> { let r = b.get(i..i + n).ok_or("the file ends early")?; i += n; Ok(r) };
        while !done {
            match take(1)?[0] {
                1 => { let x = take(3)?; if x[0] > 7 { return Err("turn".into()); } let a = i16::from_le_bytes([x[1], x[2]]); if (a as i128).abs() > N { return Err("turn too large".into()); }
                    c.branches += 1; c.flips += (x[0] >> 2 & 1) as u64; path.push((Turn { flip: x[0] & 4 != 0, quarter: x[0] & 3, a }, 0)); c.depth = c.depth.max(path.len()); continue; } // to the first child
                0 => { let n = path.len(); let x = take(2 * n + 8)?; let w: Vec<u16> = x[..2 * n].chunks(2).map(|q| u16::from_le_bytes([q[0], q[1]])).collect(); let z = [0, 4].map(|o| i32::from_le_bytes(x[2 * n + o..2 * n + o + 4].try_into().unwrap()));
                    if !leaf(self.s, self.rel, &path, &w, z, self.goal) { return Err(format!("leaf {} does not reach the goal: {path:?} {w:?}", c.leaves)); } c.leaves += 1; }
                2 => { let x = take(4)?; part(u32::from_le_bytes(x.try_into().unwrap()), &path); }
                t => return Err(format!("unknown mark {t}")) }
            loop { if path.len() == base { done = true; break; } let l = path.last_mut().unwrap(); l.1 += 1; if l.1 < self.rel.len() { break; } path.pop(); } }
        if i != b.len() { return Err("bytes left over".into()); } Ok(c) }
}
/// First line: goal in 1/10000. Then one line for each edge: n_x n_y c.
pub fn parse(t: &str) -> (Poly, i128) { let mut l = t.lines(); let goal = l.next().unwrap().trim().parse().unwrap(); let (mut n, mut c) = (vec![], vec![]);
    for x in l { let v: Vec<i128> = x.split_whitespace().map(|y| y.parse().unwrap()).collect(); assert_eq!(v.len(), 3); assert!(v[0].abs() <= 1 << 13 && v[1].abs() <= 1 << 13 && v[2].abs() <= 1 << 34 && (v[0], v[1]) != (0, 0)); n.push([v[0], v[1]]); c.push(v[2]); } assert!(goal > 0 && goal <= 10000 && n.len() >= 3); (Poly { n, c }, goal) }
/// Twice the area of S times 2^40, rounded up, from corners in whole fractions, for edges listed anticlockwise with a corner between each two neighbours.
/// Panics unless every such corner satisfies all half planes, which shows that the list is the whole boundary.
pub fn area_up(s: &Poly) -> f64 { let m = s.n.len(); let corner = |i: usize| -> (V, i128) { let (a, b, c, d) = (s.n[i], s.n[(i + 1) % m], s.c[i], s.c[(i + 1) % m]); let k = cross(a, b); assert!(k > 0, "edges are not in order"); ([c * b[1] - d * a[1], a[0] * d - b[0] * c], k) };
    let v: Vec<(V, i128)> = (0..m).map(corner).collect(); for (p, k) in &v { for j in 0..m { assert!(dot(s.n[j], *p) <= s.c[j] * k, "a corner is outside"); } }
    // each cross product p x q / (k l) rounded up to 1/2^40 of the unit square
    let mut sum = 0i128; for i in 0..m { let ((p, k), (q, l)) = (v[i], v[(i + 1) % m]); let (num, den) = (cross(p, q), k * l); sum += num.div_euclid(den) + 1; } sum as f64 }
