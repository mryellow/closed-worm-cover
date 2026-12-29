//! K5 of docs/0003 §4: sines, cosines and turned vertices against a calculation to 60 digits, in tests/reference.py.
mod common;

use check::number::{cos_sin, turn, Point, ONE, RIGHT_ANGLE};
use common::*;
use std::io::Write;
use std::process::{Command, Stdio};

#[test]
fn k5_turns_are_within_kappa_and_epsilon() {
    let mut rng = Rng(5);
    let mut angles = vec![-RIGHT_ANGLE, RIGHT_ANGLE, 1 - RIGHT_ANGLE, RIGHT_ANGLE - 1, 0, 1, -1, RIGHT_ANGLE / 2, -RIGHT_ANGLE / 2];
    angles.extend((-500..=500).map(|i| RIGHT_ANGLE / 500 * i));
    angles.extend((0..4000).map(|_| (rng.between(-1.0, 1.0) * RIGHT_ANGLE as f64) as i128));
    let mut lines = String::new();
    for &angle in &angles {
        let (cos, sin) = cos_sin(angle);
        let a = units(rng.between(0.0, 0.25));
        let v = Point { x: if rng.below(2) == 0 { a } else { -a }, y: if rng.below(2) == 0 { ONE / 4 - a } else { a - ONE / 4 } };
        let w = turn(v, (cos, sin));
        lines += &format!("{angle} {cos} {sin} {} {} {} {}\n", v.x, v.y, w.x, w.y);
    }
    let script = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/reference.py");
    let mut python = Command::new("python3").arg(script).stdin(Stdio::piped()).stdout(Stdio::piped()).spawn().unwrap();
    python.stdin.take().unwrap().write_all(lines.as_bytes()).unwrap();
    let output = python.wait_with_output().unwrap();
    let text = String::from_utf8(output.stdout).unwrap();
    println!("K5: {text}");
    assert!(output.status.success(), "too far from the reference: {text}");
    assert!(text.starts_with(&format!("compared {} angles", angles.len())) && angles.len() > 5000);
}
