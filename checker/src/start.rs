//! The head, the table of the disc's points, and the start: docs/0002 §3 and §5, docs/0003 §2.

use crate::bound::Placed;
use crate::number::{norm_up, root_down, root_up, Point, FINE, ONE, RIGHT_ANGLE};
use crate::Reason;

/// r₀ of docs/0001 §3.
pub const R0: i128 = 174_992_710_000;
/// A quarter of the length 1.
const QUARTER: i128 = ONE / 4;
/// The disc and up to four bodies, each with x, y and an angle. Body b has the slots 3b, 3b + 1 and 3b + 2.
pub const SLOTS: usize = 15;

// docs/0002 §3 and §5 with π < 3.1415926536: r₀ < 1/(2π), and the angles reach π/2, and π/4 for a square.
const PI_UP: i128 = 31_415_926_536;
const PI_UNIT: i128 = 10_000_000_000;
const _: () = assert!(2 * PI_UP * R0 < ONE * PI_UNIT);
const _: () = assert!(2 * RIGHT_ANGLE * PI_UNIT >= PI_UP * ONE && RIGHT_ANGLE % 2 == 0);

/// A box of placements. The slots of the disc, and the angle of the segment, stay 0.
#[derive(Clone, Debug)]
pub struct Cell {
    pub centre: [i128; SLOTS],
    pub half: [i128; SLOTS],
}

/// What the head and the table give.
pub struct Start {
    /// A.
    pub target: i128,
    /// The half-sides a of the rectangles.
    pub half_sides: Vec<i128>,
    /// The vertices of each body in its own frame.
    pub bodies: Vec<Vec<Point>>,
    /// The disc, as the body after the last. It never moves.
    pub disc: Placed,
    pub cell: Cell,
}

/// The whole numbers among the words of a text. The callers write the text again from them and compare.
fn numbers(text: &str) -> Vec<i128> {
    text.split_ascii_whitespace().filter_map(|word| word.parse().ok()).collect()
}

/// The fixed points of D, each tested to be in the disc of radius r₀ (docs/0002 §3).
pub fn read_table(text: &str) -> Result<Placed, Reason> {
    let points: Vec<Point> = numbers(text).chunks_exact(2).map(|c| Point { x: c[0], y: c[1] }).collect();
    let again: String = points.iter().map(|p| format!("{} {}\n", p.x, p.y)).collect();
    if points.len() != 96 || again != text {
        return Err("the table is not 96 lines of two whole numbers");
    }
    if points.iter().any(|p| p.dot(*p) > R0 * R0) {
        return Err("a point of the table is outside the disc");
    }
    Ok(Placed::new([0; 3], [0; 3], &points))
}

/// Reads the head, tests it as docs/0002 §5 asks, and makes the starting box.
pub fn read_head(text: &str, disc: Placed) -> Result<Start, Reason> {
    let found = numbers(text);
    let [1, target, reach, sides @ ..] = &found[..] else {
        return Err("the head does not have the form of docs/0003 §2");
    };
    let mut again = format!("cover-certificate 1\nA {target}\nsegment {reach}\n");
    for pair in sides.chunks(2) {
        again += &format!("rectangle {} {}\n", pair[0], pair.last().unwrap_or(&0));
    }
    if again != text || ![2, 4, 6].contains(&sides.len()) {
        return Err("the head does not have the form of docs/0003 §2");
    }
    if found.iter().any(|n| !(0..ONE).contains(n)) {
        return Err("a number of the head is not from 0 to 2^40 - 1");
    }
    if reach % 2 != 0 {
        return Err("the segment's U is odd");
    }

    let segment = vec![Point { x: QUARTER, y: 0 }, Point { x: -QUARTER, y: 0 }];
    test_reach(*target, *reach, &segment)?;
    let mut start = Start {
        target: *target,
        half_sides: Vec::new(),
        bodies: vec![segment],
        disc,
        cell: Cell { centre: [0; SLOTS], half: [0; SLOTS] },
    };
    // docs/0001 §3: the segment's origin is searched in the first quadrant only.
    for slot in [0, 1] {
        start.cell.centre[slot] = reach / 2;
        start.cell.half[slot] = reach / 2;
    }
    for pair in sides.chunks_exact(2) {
        let (a, reach) = (pair[0], pair[1]);
        let b = QUARTER - a;
        if a <= 0 || b <= 0 {
            return Err("a rectangle's half-side is not between 0 and 2^38");
        }
        let corners = vec![Point { x: a, y: b }, Point { x: -a, y: b }, Point { x: -a, y: -b }, Point { x: a, y: -b }];
        test_reach(*target, reach, &corners)?;
        let slot = 3 * start.bodies.len();
        start.cell.half[slot] = reach;
        start.cell.half[slot + 1] = reach;
        // docs/0001 §3: a square looks the same after a right angle, any other rectangle after two.
        start.cell.half[slot + 2] = if a == b { RIGHT_ANGLE / 2 } else { RIGHT_ANGLE };
        start.half_sides.push(a);
        start.bodies.push(corners);
    }
    Ok(start)
}

/// The two tests of U_b in docs/0002 §5.
fn test_reach(target: i128, reach: i128, vertices: &[Point]) -> Result<(), Reason> {
    for v in vertices {
        // The least vertex is the one that matters for m_b, so every vertex is tested.
        if hull_with_point_down(reach * reach + v.dot(*v)) <= target * ONE {
            return Err("a U is too small: e(√(U² + m²)) is not more than A");
        }
        // docs/0001 §8, Lemma 2. |v| is rounded up.
        if 10 * (reach * FINE + norm_up(*v)) > 6 * ONE * FINE {
            return Err("a U is too great: U + |v| is more than 0.6");
        }
    }
    Ok(())
}

/// e(s) of docs/0001 §3 as an area, from s², rounded down throughout.
fn hull_with_point_down(square: i128) -> i128 {
    assert!(square > R0 * R0);
    let half_disc = R0 * R0 * 314_159 / 200_000; // down, with 3.14159 < π
    let ratio = R0 * FINE * ONE / root_up(square); // r₀/s, down, with s rounded up
    let tangent = R0 * root_down(square - R0 * R0) / FINE; // down, with the root rounded down
    half_disc + R0 * R0 * ratio / ONE + tangent // down
}
