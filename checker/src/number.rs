//! Whole-number arithmetic, docs/0002 §3. Four units occur:
//!   a length, sine, cosine or angle is in units of u = 2^-40;
//!   an area, being a product of two of those, is in units of 2^-80;
//!   an upper bound of a length ("fine") is in units of 2^-60;
//!   a product of two fine lengths is in units of 2^-120.
//! No shifts are used, because a shift drops high bits without an overflow. `/` of numbers >= 0 rounds down.

use std::ops::{Add, Sub};

/// The number 1 as a length. Also the step from units of 2^-80 to units of 2^-120.
pub const ONE: i128 = 1 << 40;
/// The step from a length to a fine length.
pub const FINE: i128 = 1 << 20;
/// The greatest angle of docs/0003 §2, at least π/2.
pub const RIGHT_ANGLE: i128 = 1_727_109_529_600;
/// Terms taken of each series of docs/0001 §8.
const TERMS: i128 = 12;

#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Point {
    pub x: i128,
    pub y: i128,
}

impl Point {
    pub fn cross(self, other: Point) -> i128 {
        self.x * other.y - self.y * other.x
    }
    pub fn dot(self, other: Point) -> i128 {
        self.x * other.x + self.y * other.y
    }
}

impl Add for Point {
    type Output = Point;
    fn add(self, other: Point) -> Point {
        Point { x: self.x + other.x, y: self.y + other.y }
    }
}

impl Sub for Point {
    type Output = Point;
    fn sub(self, other: Point) -> Point {
        Point { x: self.x - other.x, y: self.y - other.y }
    }
}

/// a / b, rounded up.
pub fn divide_up(a: i128, b: i128) -> i128 {
    assert!(a >= 0 && b > 0);
    (a + b - 1) / b
}

/// a times the length or angle h, in the unit of a, rounded up. Splitting a keeps a product of three lengths within i128.
pub fn times_up(a: i128, h: i128) -> i128 {
    assert!(a >= 0 && h >= 0);
    a / ONE * h + divide_up(a % ONE * h, ONE)
}

/// a / b to the nearest whole number, for a of either sign.
fn nearest(a: i128, b: i128) -> i128 {
    (a + b / 2).div_euclid(b)
}

/// The square root of an area as a fine length, rounded down.
pub fn root_down(area: i128) -> i128 {
    (area * ONE).isqrt()
}

/// The square root of an area as a fine length, rounded up.
pub fn root_up(area: i128) -> i128 {
    let root = root_down(area);
    if root * root == area * ONE { root } else { root + 1 }
}

/// |p| as a fine length, rounded up.
pub fn norm_up(p: Point) -> i128 {
    root_up(p.dot(p))
}

/// Cosine and sine within κ = u, by the series of docs/0001 §8, summed in units of 2^-60.
/// For |angle| <= RIGHT_ANGLE < 1.5708 the terms left out come to at most 1.5708^24 / 24! < 2^-60. A term is off by less than
/// 1 unit of 2^-60 from its roundings and those of the terms before it, so a sum by less than 12. Rounding to the nearest u adds u/2.
pub fn cos_sin(angle: i128) -> (i128, i128) {
    assert!(angle.abs() <= RIGHT_ANGLE);
    let one = ONE * FINE;
    let square = nearest(angle * angle, FINE); // to the nearest: counted in κ
    let (mut cos, mut sin) = (0, 0);
    let (mut even, mut odd) = (one, angle * FINE);
    for k in 0..TERMS {
        cos += even;
        sin += odd;
        even = -nearest(even * square, one * (2 * k + 1) * (2 * k + 2)); // to the nearest: counted in κ
        odd = -nearest(odd * square, one * (2 * k + 2) * (2 * k + 3)); // to the nearest: counted in κ
    }
    (nearest(cos, FINE), nearest(sin, FINE)) // to the nearest: counted in κ
}

/// The rounded vertex ṽ of docs/0001 §8: C v + S Jv, each coordinate to the nearest u.
/// It is within √2 κ|v| + u/√2 < √2 · 0.26 u + 0.71 u < 1.1 u of R(angle)v, so within ε = 2u (docs/0002 §3).
pub fn turn(v: Point, (cos, sin): (i128, i128)) -> Point {
    Point { x: nearest(cos * v.x - sin * v.y, ONE), y: nearest(cos * v.y + sin * v.x, ONE) } // to the nearest: counted in ε
}
