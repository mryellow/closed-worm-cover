//! K6 of docs/0003 §4, the start, and the form of the head and the table.
mod common;

use check::number::{ONE, RIGHT_ANGLE};
use check::start::{read_head, read_table};
use common::*;
use std::f64::consts::PI;

const SIDE: f64 = 0.08635;

fn head(a: f64, segment: i128, side: i128, reach: i128) -> String {
    format!("cover-certificate 1\nA {}\nsegment {segment}\nrectangle {side} {reach}\n", units(a))
}

/// Why a head is refused, or "" if it is accepted.
fn answer(head: &str) -> &'static str {
    read_head(head, read_table(TABLE).unwrap()).err().unwrap_or("")
}

/// The least U with e(√(U² + m²)) > A, by docs/0001 §3 with the true π and r.
fn least_reach(a: f64, m: f64) -> f64 {
    let r = 0.5 / PI;
    let e = |s: f64| r * r * (PI / 2.0 + r / s) + r * (s * s - r * r).sqrt();
    let (mut low, mut high) = (0.0, 0.6);
    for _ in 0..60 {
        let middle = (low + high) / 2.0;
        if e(f64::hypot(middle, m)) > a { high = middle } else { low = middle }
    }
    high
}

#[test]
fn k6_a_reach_that_is_too_small_is_refused() {
    let mut compared = 0;
    for a in [0.092, 0.1, 0.1023] {
        let even = |x: f64| units(x) / 2 * 2;
        let segment = least_reach(a, 0.25);
        let rectangle = least_reach(a, f64::hypot(SIDE, 0.25 - SIDE));
        let (near, less) = (1.00001, 0.999);
        assert_eq!(answer(&head(a, even(segment * near), units(SIDE), units(rectangle * near))), "");
        for (first, second) in [(less, near), (near, less)] {
            let why = answer(&head(a, even(segment * first), units(SIDE), units(rectangle * second)));
            assert!(why != "", "accepted: a U too small by one part in 1,000");
            assert!(why.starts_with("a U is too small"), "{why}");
            compared += 1;
        }
    }
    assert_eq!(compared, 6);
}

#[test]
fn k6_a_reach_that_is_too_great_is_refused() {
    let size = f64::hypot(SIDE, 0.25 - SIDE);
    for (segment, rectangle, good) in [
        (0.35 - 1e-9, 0.6 - size - 1e-9, true),
        (0.35 + 1e-9, 0.3, false),
        (0.3, 0.6 - size + 1e-9, false),
    ] {
        let why = answer(&head(0.1, units(segment) / 2 * 2, units(SIDE), units(rectangle)));
        assert!(good || why != "", "accepted: a U with U + |v| more than 0.6");
        assert!(why.starts_with(if good { "" } else { "a U is too great" }) && good == (why == ""), "{why}");
    }
}

#[test]
fn k6_a_table_with_a_point_outside_the_disc_is_refused() {
    assert!(read_table(TABLE).is_ok());
    let outside = TABLE.replacen("174992710000 0\n", "174992710001 0\n", 1);
    assert_ne!(outside, TABLE);
    let why = read_table(&outside).err();
    assert!(why.is_some(), "accepted: a point outside the disc");
    assert_eq!(why, Some("a point of the table is outside the disc"));
    let short = TABLE.split_once('\n').unwrap().1;
    for bad in [short, &TABLE[..TABLE.len() - 1], &format!("{TABLE}0 0\n"), &TABLE.replacen(' ', "  ", 1), &TABLE.replace(" 0\n", " -0\n")] {
        assert!(read_table(bad).is_err(), "accepted: a table with a wrong form");
    }
}

#[test]
fn a_head_with_a_wrong_form_is_refused() {
    let u = units(0.3) / 2 * 2;
    let good = head(0.1, u, units(SIDE), u);
    assert_eq!(answer(&good), "");
    let line = format!("rectangle {} {u}\n", units(SIDE));
    let mut compared = 0;
    for bad in [
        good.replace("certificate 1", "certificate 2"),
        good.replace("segment ", "segment  "),
        good.replace("A ", "A 0"),
        good.replace("A ", "A +"),
        good.replace("\n", "\r\n"),
        good.trim_end().to_string(),
        good.clone() + "\n",
        good.clone() + "rectangle 5\n",
        good.replace(&line, ""),
        good.clone() + &line.repeat(3),
        String::new(),
        head(0.1, u, 0, u),
        head(0.1, u, ONE / 4, u),
        head(0.1, u, ONE / 4 + 5, u),
        head(0.1, u, ONE, u),
        head(0.1, u + 1, units(SIDE), u),
        head(0.0, u, units(SIDE), u),
        head(0.1, u, units(SIDE), 0),
        head(0.1, ONE, units(SIDE), u),
    ] {
        assert!(answer(&bad) != "", "accepted: a head with a wrong form: {bad:?}");
        compared += 1;
    }
    assert_eq!(compared, 19);
    assert_eq!(answer(&(good.clone() + &line.repeat(2))), "");
}

/// docs/0003 §2, the starting box.
#[test]
fn the_starting_box_is_that_of_the_format() {
    let u = units(0.3) / 2 * 2;
    let cell = start(&(head(0.1, u, units(SIDE), u - 7) + &format!("rectangle {} {u}\n", ONE / 8))).cell;
    let long = 1_727_109_529_600;
    assert_eq!(long, RIGHT_ANGLE);
    assert_eq!(cell.centre, [u / 2, u / 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]);
    assert_eq!(cell.half, [u / 2, u / 2, 0, u - 7, u - 7, long, u, u, 863_554_764_800, 0, 0, 0, 0, 0, 0]);
}
