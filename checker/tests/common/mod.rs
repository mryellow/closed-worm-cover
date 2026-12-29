//! Shared by the tests. Floating point and wrapping arithmetic are allowed here. Areas and hulls are separate from the checker's.
#![allow(dead_code)]

use check::bound::{bound, closes, Polygon};
use check::number::{cos_sin, turn, ONE};
use check::start::{read_head, read_table, Cell, Start, SLOTS};
use std::f64::consts::PI;

pub const TABLE: &str = include_str!("../../disc96.txt");
pub type Item = (usize, usize);

pub fn real(n: i128) -> f64 {
    n as f64 / ONE as f64
}

pub fn units(x: f64) -> i128 {
    (x * ONE as f64).round() as i128
}

/// Splitmix64.
pub struct Rng(pub u64);

impl Rng {
    pub fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }
    pub fn unit(&mut self) -> f64 {
        (self.next() >> 11) as f64 / (1u64 << 53) as f64
    }
    pub fn between(&mut self, low: f64, high: f64) -> f64 {
        low + (high - low) * self.unit()
    }
    pub fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
}

pub fn start(head: &str) -> Start {
    read_head(head, read_table(TABLE).unwrap()).unwrap()
}

pub type P = (f64, f64);

fn cross(o: P, a: P, b: P) -> f64 {
    (a.0 - o.0) * (b.1 - o.1) - (a.1 - o.1) * (b.0 - o.0)
}

/// The indices of the hull's vertices, anticlockwise.
pub fn hull(points: &[P]) -> Vec<usize> {
    let mut order: Vec<usize> = (0..points.len()).collect();
    order.sort_by(|&i, &j| points[i].partial_cmp(&points[j]).unwrap());
    let mut chain: Vec<usize> = Vec::new();
    for pass in 0..2 {
        let base = chain.len();
        for &i in &order {
            while chain.len() >= base + 2 && cross(points[chain[chain.len() - 2]], points[chain[chain.len() - 1]], points[i]) <= 0.0 {
                chain.pop();
            }
            chain.push(i);
        }
        chain.pop();
        if pass == 0 {
            order.reverse();
        }
    }
    chain
}

pub fn area(points: &[P]) -> f64 {
    (0..points.len()).map(|i| (points[i], points[(i + 1) % points.len()])).map(|(p, q)| p.0 * q.1 - p.1 * q.0).sum::<f64>() / 2.0
}

fn turned(v: P, angle: f64) -> P {
    (angle.cos() * v.0 - angle.sin() * v.1, angle.cos() * v.1 + angle.sin() * v.0)
}

/// The vertices of the true bodies at a placement, with their items.
pub fn true_vertices(start: &Start, place: &[f64; SLOTS]) -> Vec<(Item, P)> {
    let mut found = Vec::new();
    for (b, shape) in start.bodies.iter().enumerate() {
        for (j, v) in shape.iter().enumerate() {
            let w = turned((real(v.x), real(v.y)), place[3 * b + 2]);
            found.push(((b, j), (place[3 * b] + w.0, place[3 * b + 1] + w.1)));
        }
    }
    found
}

/// The area of the hull of the true bodies, with the disc of radius 1/(2π) as a polygon of 3,000 sides inside it.
pub fn true_hull_area(start: &Start, place: &[f64; SLOTS]) -> f64 {
    let mut points: Vec<P> = true_vertices(start, place).into_iter().map(|(_, p)| p).collect();
    points.extend((0..3000).map(|i| turned((0.5 / PI, 0.0), 2.0 * PI * i as f64 / 3000.0)));
    let around: Vec<P> = hull(&points).into_iter().map(|i| points[i]).collect();
    area(&around)
}

/// The place of an item of a list on the rounded bodies: turned to ṽ at the centre, and from there by the rest of the angle.
pub fn rounded_vertex(start: &Start, cell: &Cell, (b, j): Item, place: &[f64; SLOTS]) -> P {
    if b == start.bodies.len() {
        let v = start.disc.vertices[j].v;
        return (real(v.x), real(v.y));
    }
    let v = turn(start.bodies[b][j], cos_sin(cell.centre[3 * b + 2]));
    let w = turned((real(v.x), real(v.y)), place[3 * b + 2] - real(cell.centre[3 * b + 2]));
    (place[3 * b] + w.0, place[3 * b + 1] + w.1)
}

/// The items of the hull at a placement: vertices of the bodies and points of the table.
pub fn hull_items(start: &Start, place: &[f64; SLOTS]) -> Vec<Item> {
    let mut all = true_vertices(start, place);
    let table = start.disc.vertices.iter().enumerate();
    all.extend(table.map(|(j, w)| ((start.bodies.len(), j), (real(w.v.x), real(w.v.y)))));
    let points: Vec<P> = all.iter().map(|(_, p)| *p).collect();
    hull(&points).into_iter().map(|i| all[i].0).collect()
}

pub fn centre(cell: &Cell) -> [f64; SLOTS] {
    cell.centre.map(real)
}

/// Writes a list as docs/0003 §2 says. The last item of a run at the end stands alone, which K4 uses.
pub fn write_polygon(out: &mut Vec<u8>, disc: usize, polygon: &Polygon) {
    let less = u16::try_from(polygon.weight - 1).unwrap();
    out.extend(less.to_le_bytes());
    let count_at = out.len();
    out.push(0);
    let items = &polygon.items;
    let mut i = 0;
    while i < items.len() {
        let (b, j) = items[i];
        let mut run = 1;
        if b < disc {
            out.push(0x80 + 4 * b as u8 + j as u8);
        } else {
            while i + run + 1 < items.len() && items[i + run] == (disc, (j + run) % 96) {
                run += 1;
            }
            out.extend([j as u8, run as u8]);
        }
        i += run;
        out[count_at] += 1;
    }
}

/// Finds a certificate by bisection. It closes a box when the hull's list at the centre has a bound more than `goal`.
pub struct Builder {
    pub start: Start,
    pub goal: i128,
    pub part_depth: usize,
    pub tree: Vec<u8>,
    pub parts: Vec<Vec<u8>>,
    pub closed: usize,
}

impl Builder {
    pub fn new(head: &str, goal: i128, part_depth: usize) -> Builder {
        Builder { start: start(head), goal, part_depth, tree: Vec::new(), parts: Vec::new(), closed: 0 }
    }

    pub fn build(&mut self) {
        let cell = self.start.cell.clone();
        let mut tree = Vec::new();
        self.visit(&cell, 0, &mut tree);
        self.tree = tree;
    }

    fn visit(&mut self, cell: &Cell, depth: usize, out: &mut Vec<u8>) {
        if depth == self.part_depth {
            out.push(0x7F);
            let mut part = Vec::new();
            self.visit_inside(cell, depth, &mut part);
            self.parts.push(part);
        } else {
            self.visit_inside(cell, depth, out);
        }
    }

    fn visit_inside(&mut self, cell: &Cell, depth: usize, out: &mut Vec<u8>) {
        assert!(depth < 100, "the bisection does not end");
        let disc = self.start.bodies.len();
        let mut items = hull_items(&self.start, &centre(cell));
        self.thin(cell, &mut items);
        let last = items.iter().rposition(|item| item.0 == disc).unwrap_or(items.len() - 1);
        let count = items.len();
        items.rotate_left((last + 1) % count);
        // Every third box holds its list twice, so that there are boxes with two weights.
        let weights: &[i128] = if self.closed % 3 == 0 { &[40_000, 25_536] } else { &[65_536] };
        let polygons: Vec<Polygon> = weights.iter().map(|&weight| Polygon { weight, items: items.clone() }).collect();
        if bound(&self.start, cell, &polygons).is_ok_and(|b| closes(b, self.goal)) {
            self.closed += 1;
            out.push(0x80 + polygons.len() as u8);
            for polygon in &polygons {
                write_polygon(out, disc, polygon);
            }
            return;
        }
        // An angle turns a vertex by at most 0.25 of itself. The halves are worked out here and not by the checker.
        let size = |i: usize| cell.half[i] as f64 * if i % 3 == 2 { 0.2 } else { 1.0 };
        let slot = (0..SLOTS).max_by(|&i, &j| size(i).partial_cmp(&size(j)).unwrap()).unwrap();
        out.push(if slot < 2 { slot as u8 } else { slot as u8 - 1 });
        for side in [-1, 1] {
            let mut child = cell.clone();
            child.half[slot] /= 2;
            child.centre[slot] += side * child.half[slot];
            self.visit(&child, depth + 1, out);
        }
    }
}

impl Builder {
    /// Takes items out of a hull's list until no product is so small that the box may change its sign. A disc's point goes first.
    fn thin(&self, cell: &Cell, items: &mut Vec<Item>) {
        let (place, disc) = (centre(cell), self.start.bodies.len());
        let moves = |(b, _): Item| real(cell.half[3 * b]).hypot(real(cell.half[3 * b + 1])) + 0.25 * real(cell.half[3 * b + 2]);
        let mut i = 0;
        while i < items.len() && items.len() > 3 {
            let (a, b) = (items[i], items[(i + 1) % items.len()]);
            let (p, q) = (rounded_vertex(&self.start, cell, a, &place), rounded_vertex(&self.start, cell, b, &place));
            let change = p.0.hypot(p.1) * moves(b) + q.0.hypot(q.1) * moves(a) + moves(a) * moves(b);
            if a.0 != b.0 && p.0 * q.1 - p.1 * q.0 <= 1.01 * change {
                items.remove(if b.0 == disc { (i + 1) % items.len() } else { i });
                i = 0;
            } else {
                i += 1;
            }
        }
    }
}

/// A new empty directory under cargo's own directory for tests.
pub fn directory(name: &str) -> std::path::PathBuf {
    let path = std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join(name);
    let _ = std::fs::remove_dir_all(&path);
    std::fs::create_dir_all(&path).unwrap();
    path
}

pub fn write_certificate(path: &std::path::Path, head: &str, tree: &[u8], parts: &[Vec<u8>]) {
    std::fs::write(path.join("head"), head).unwrap();
    std::fs::write(path.join("tree"), tree).unwrap();
    for (n, part) in parts.iter().enumerate() {
        std::fs::write(path.join(format!("part-{n}")), part).unwrap();
    }
}
