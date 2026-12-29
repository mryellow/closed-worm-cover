//! K4 of docs/0003 §4: a small certificate, and what is refused after a change to it. All through the program itself.
mod common;

use check::number::ONE;
use common::*;
use std::path::Path;
use std::process::Command;

const A: i128 = 9 * ONE / 100 + 1;

fn head(rectangle_reach: i128) -> String {
    let segment_reach = units(0.21) / (1 << 20) * (1 << 20);
    format!("cover-certificate 1\nA {A}\nsegment {segment_reach}\nrectangle {} {rectangle_reach}\n", units(0.08635))
}

/// A certificate with some room above A in every box, so that a small change to a weight does not make a bound fail.
fn build(rectangle_reach: i128) -> (String, Builder) {
    let head = head(rectangle_reach);
    let mut builder = Builder::new(&head, A + ONE / 10_000, 7);
    builder.build();
    (head, builder)
}

/// Runs the program. Gives whether it accepts, after a test that the exit code and the last line agree, and what it printed.
fn run(directory: &Path, threads: &str) -> (bool, String) {
    let output = Command::new(env!("CARGO_BIN_EXE_check")).arg(directory).arg(threads).output().unwrap();
    let text = String::from_utf8(output.stdout).unwrap();
    let last = text.lines().last().unwrap_or("").to_string();
    let accepts = output.status.success();
    assert_eq!(accepts, last.starts_with("ACCEPTED"), "the exit code and the last line differ: {last}");
    assert_eq!(!accepts, last.starts_with("REFUSED"), "the exit code and the last line differ: {last}");
    assert_eq!(text.matches("ACCEPTED").count(), usize::from(accepts));
    (accepts, last)
}

#[test]
fn k4_changes_to_a_good_certificate_are_refused() {
    let (head, good) = build(units(0.21) / (1 << 20) * (1 << 20));
    let parts = good.parts.len();
    assert!(parts > 10 && good.closed > 200);
    let path = directory("k4");
    write_certificate(&path, &head, &good.tree, &good.parts);
    for threads in ["1", "3"] {
        let (accepts, line) = run(&path, threads);
        assert!(accepts, "refused: the good certificate: {line}");
        assert!(line.contains(&format!("{A}/2^40 = 0.0900000000")) && line.contains(&units(0.08635).to_string()));
    }

    let mut refused = 0;
    // Writes other bytes to a file, or takes it away, and puts everything back after the run.
    let mut case = |name: &str, file: &str, bytes: Option<Vec<u8>>, reason: &str| {
        let place = path.join(file);
        let before = std::fs::read(&place).ok();
        match bytes {
            Some(bytes) => std::fs::write(&place, bytes).unwrap(),
            None => std::fs::remove_file(&place).unwrap(),
        }
        let (accepts, line) = run(&path, "2");
        assert!(!accepts, "accepted: {name}");
        assert!(line.contains(reason) && line.contains(file), "{name}: {line}");
        match before {
            Some(bytes) => std::fs::write(&place, bytes).unwrap(),
            None => std::fs::remove_file(&place).unwrap(),
        }
        refused += 1;
    };

    // The last item of this part is one point of the disc, a run of length 1.
    let n = good.parts.iter().position(|part| part.ends_with(&[1])).unwrap();
    let (name, part) = (format!("part-{n}"), good.parts[n].clone());
    let short = "the file ends too soon";
    case("a part without its last byte", &name, Some(part[..part.len() - 1].to_vec()), short);
    case("a tree without its last byte", "tree", Some(good.tree[..good.tree.len() - 1].to_vec()), short);
    case("an empty tree", "tree", Some(Vec::new()), short);
    let left = "bytes are left over";
    for extra in [0x00, 0x01, 0x7F] {
        case("a part with a byte added", &name, Some([&part[..], &[extra]].concat()), left);
        case("a tree with a byte added", "tree", Some([&good.tree[..], &[extra]].concat()), left);
    }
    for at in 0..good.tree.len() {
        let mut bytes = good.tree.clone();
        bytes.remove(at);
        case("a tree without one of its bytes", "tree", Some(bytes), "");
    }
    case("the first part missing", "part-0", None, "cannot be read");
    case("the last part missing", &format!("part-{}", parts - 1), None, "cannot be read");
    case("the head missing", "head", None, "cannot be read");
    for extra in ["note", "part-00", "Head", &format!("part-{parts}")] {
        case("an extra file", extra, Some(part.clone()), "does not name this file");
    }
    case("a part named inside a part", "part-0", Some(vec![0x7F]), "a part is named inside a part");
    case("a byte with no meaning", "part-0", Some(vec![5]), "no meaning");
    case("a vertex that does not exist", "part-0", Some(vec![0x81, 255, 255, 1, 0x82]), "a vertex that does not exist");
    case("a run that does not exist", "part-0", Some(vec![0x81, 255, 255, 1, 0, 97]), "a run of points that does not exist");
    case("a polygon with no items", "part-0", Some(vec![0x81, 255, 255, 0]), "no items");

    // A part that is one closed box with one polygon has its weight less 1 in bytes 1 and 2.
    let n = good.parts.iter().position(|part| part.starts_with(&[0x81, 255, 255])).unwrap();
    let mut bytes = good.parts[n].clone();
    bytes[1] = 254;
    case("weights that add to one unit less", &format!("part-{n}"), Some(bytes), "the weights do not add");

    let higher = head.replace(&format!("A {A}"), &format!("A {}", 97 * ONE / 1000));
    case("a higher A, for which each U is too small", "head", Some(higher.into_bytes()), "");
    println!("K4: {refused} changes refused");
    assert!(refused == 23 + good.tree.len());
    assert!(run(&path, "2").0, "the certificate was not put back");
}

/// The box is good but for a half-width that is odd when it is halved, and the half that is left out is one unit wide.
#[test]
fn k4_an_odd_half_width_that_is_halved_is_refused() {
    let (head, odd) = build(units(0.21) | 1);
    let path = directory("k4-odd");
    write_certificate(&path, &head, &odd.tree, &odd.parts);
    let (accepts, line) = run(&path, "2");
    assert!(!accepts, "accepted: an odd half-width halved");
    assert!(line.contains("an odd half-width is halved"), "{line}");
}

#[test]
fn a_bound_that_is_not_more_than_a_is_refused() {
    let (head, good) = build(units(0.21) / (1 << 20) * (1 << 20));
    let path = directory("k4-bound");
    // The whole tree is one box, closed by the points of the disc alone. Their area is 0.0795, less than A.
    write_certificate(&path, &head, &[0x81, 255, 255, 1, 0, 96], &[]);
    let (accepts, line) = run(&path, "2");
    assert!(!accepts, "accepted: a bound less than A");
    assert!(line.contains("the bound of a closed box is not more than A") && !good.parts.is_empty(), "{line}");
}

/// docs/0002 §5 allows U = 0. The points of the disc alone close the box of width 0.
#[test]
fn a_reach_of_zero_is_allowed_and_a_width_of_zero_cannot_be_halved_for_ever() {
    let path = directory("zero");
    let head = format!("cover-certificate 1\nA 1\nsegment 0\nrectangle {} 0\n", ONE / 8);
    write_certificate(&path, &head, &[0x81, 0xFF, 0xFF, 1, 0, 96], &[]);
    let (accepts, line) = run(&path, "1");
    assert!(accepts, "refused: a reach of 0: {line}");
    write_certificate(&path, &head, &vec![0; 5_000_000], &[]);
    let (accepts, line) = run(&path, "1");
    assert!(!accepts && line.contains("the file ends too soon"), "{line}");
}
