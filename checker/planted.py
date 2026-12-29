#!/usr/bin/env python3
"""Shows that the tests of the checker can fail (docs/0003 §4). For each planted fault it copies the crate to a temporary directory,
changes the source there, and requires that the test compiles, fails, and fails for the reason expected. The unchanged copy must pass
first. Usage: planted.py [word], to run only the faults whose test or name has the word."""
import pathlib
import shutil
import subprocess
import sys
import tempfile

CRATE = pathlib.Path(__file__).resolve().parent
ABOVE_LISTS = "above the area of the lists"
STOPPED = "refused: the good certificate: REFUSED: "

# (test file, start of the test's name, what is planted, source file, [(old text, new text)], what the failure must say)
FAULTS = [
    ("bound", "k1", "the second-order terms are left out", "bound.rs",
     [("for i in 0..SLOTS {\n        let bend", "for i in 0..0 {\n        let bend")], ABOVE_LISTS),
    ("bound", "k1", "the rests are left out", "bound.rs", [("let mut loss = list.rests;", "let mut loss = 0;")], ABOVE_LISTS),
    ("bound", "k1", "a weight counts double", "bound.rs",
     [("total += polygon.weight * (", "total += 2 * polygon.weight * (")], ABOVE_LISTS),
    ("bound", "k1", "wrong sign: first order, angle, different bodies", "bound.rs",
     [("gradient[a_turn] -= q.dot(v)", "gradient[a_turn] += q.dot(v)")], ABOVE_LISTS),
    ("bound", "k1", "wrong sign: first order, angle, one body", "bound.rs",
     [("gradient[a_turn] += t.dot(u)", "gradient[a_turn] -= t.dot(u)")], ABOVE_LISTS),
    ("bound", "k1", "wrong sign: second order, shift and angle", "bound.rs",
     [("add(bx, a_turn, -v.x * ONE)", "add(bx, a_turn, v.x * ONE)")], ABOVE_LISTS),
    ("bound", "k1", "wrong sign: second order, angle twice, one body", "bound.rs",
     [("second[a_turn][a_turn] -= t.cross(u)", "second[a_turn][a_turn] += t.cross(u)")], ABOVE_LISTS),
    ("bound", "k2", "condition 3 is left out", "bound.rs", [("windings != 1", "windings == 0")], "accepted: a list that winds twice"),
    ("bound", "k3", "condition 2 is tested only at the centre", "bound.rs",
     [("p.cross(q) * ONE <= change", "p.cross(q) <= 0")], "accepted: a product that is positive only at the centre"),
    ("certificate", "k4_changes", "a file that ends too soon goes on", "tree.rs",
     [('*self.bytes.get(self.next).ok_or("the file ends too soon")?', "*self.bytes.get(self.next).unwrap_or(&1)"),
      ("self.next += 1;", "self.next = (self.next + 1).min(self.bytes.len());")],
     "accepted: a part without its last byte"),
    ("certificate", "k4_changes", "bytes left over are not seen", "tree.rs",
     [("self.next != self.bytes.len()", "false")], "accepted: a part with a byte added"),
    ("certificate", "k4_changes", "a missing part is passed over", "certificate.rs",
     [('let bytes = fs::read(directory.join(file)).map_err(|_| refuse("the file cannot be read", file))?;',
       "let Ok(bytes) = fs::read(directory.join(file)) else { return Ok(()) };")], "accepted: the first part missing"),
    ("certificate", "k4_changes", "an extra file is not seen", "certificate.rs",
     [("!named.contains(&name)", "false")], "accepted: an extra file"),
    ("certificate", "k4_changes", "the sum of the weights is not tested", "bound.rs",
     [("sum::<i128>() != WHOLE", "sum::<i128>() == 0")], "accepted: weights that add to one unit less"),
    ("certificate", "k4_an_odd", "an odd half-width may be halved", "tree.rs",
     [("cell.half[slot] % 2 != 0", "false")], "accepted: an odd half-width halved"),
    ("certificate", "k4_changes", "a part may be named inside a part", "tree.rs",
     [('parts.as_deref_mut().ok_or("a part is named inside a part")?.push(cell);',
       "if let Some(parts) = parts.as_deref_mut() { parts.push(cell) }")], "accepted: a part named inside a part"),
    ("certificate", "a_bound", "the bound is not compared with A", "tree.rs",
     [("!closes(bound(start, &cell, &polygons)?, start.target)", "!closes(bound(start, &cell, &polygons)?, 0)")],
     "accepted: a bound less than A"),
    ("certificate", "k4_changes", "an overflow in one part", "certificate.rs",
     [("check_tree(&mut reader, start, cell, parts)?;",
       'if file == "part-3" { let _ = std::hint::black_box(std::hint::black_box(i128::MAX) + 1); }\n'
       "        check_tree(&mut reader, start, cell, parts)?;")], STOPPED + "an overflow or another panic"),
    ("certificate", "k4_changes", "a panic in a thread, between two parts", "certificate.rs",
     [("accepted += 1;", 'accepted += 1;\n            if n == 5 { panic!("planted") }')], STOPPED + "a panic"),
    ("certificate", "k4_changes", "a panic in the first thread", "certificate.rs",
     [("let queue = Mutex", 'if parts.len() > 5 { panic!("planted") }\n    let queue = Mutex')], STOPPED + "a panic"),
    ("certificate", "k4_changes", "a thread stops before its work is done", "certificate.rs",
     [("accepted += 1;", "accepted += 1;\n            if n == 5 { break; }")], STOPPED + "not every part was checked"),
    ("turn", "k5", "the sums are cut to five terms", "number.rs",
     [("const TERMS: i128 = 12;", "const TERMS: i128 = 5;")], "too far from the reference"),
    ("turn", "k5", "a vertex is always rounded down by 2 units", "number.rs",
     [("nearest(cos * v.x - sin * v.y, ONE)", "(cos * v.x - sin * v.y).div_euclid(ONE) - 2"),
      ("nearest(cos * v.y + sin * v.x, ONE)", "(cos * v.y + sin * v.x).div_euclid(ONE) - 2")], "too far from the reference"),
    ("start", "k6", "e is not compared with A", "start.rs", [("<= target * ONE", "<= 0")], "accepted: a U too small"),
    ("start", "k6", "U + |v| is not compared with 0.6", "start.rs", [("> 6 * ONE * FINE", "> 60 * ONE * FINE")], "accepted: a U with U + |v|"),
    ("start", "k6", "the points of the table are not tested", "start.rs",
     [("p.dot(*p) > R0 * R0", "p.dot(*p) > ONE * ONE")], "accepted: a point outside the disc"),
    ("start", "k6", "the form of the table is not tested", "start.rs", [(" || again != text", "")], "accepted: a table with a wrong form"),
    ("start", "a_head", "the form of the head is not tested", "start.rs", [("again != text || ", "")], "accepted: a head with a wrong form"),
]


def cargo(copy, *arguments):
    # Built as for use, with --release, so that an overflow is seen in that build too.
    command = ["cargo", "test", "--release", "--offline", "--jobs", "4", *arguments]
    done = subprocess.run(command, cwd=copy, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    return done.returncode, done.stdout


def fresh_copy(copy):
    for name in ["src", "tests"]:
        shutil.rmtree(copy / name, ignore_errors=True)
        shutil.copytree(CRATE / name, copy / name, copy_function=shutil.copy)
    for name in ["Cargo.toml", "Cargo.lock", "disc96.txt"]:
        shutil.copy(CRATE / name, copy / name)


def main():
    word = sys.argv[1] if len(sys.argv) > 1 else ""
    faults = [fault for fault in FAULTS if word in fault[1] + " " + fault[2]]
    missed = 0
    with tempfile.TemporaryDirectory(prefix="planted-") as name:
        copy = pathlib.Path(name)
        fresh_copy(copy)
        code, output = cargo(copy)
        if code != 0:
            sys.exit("the unchanged copy does not pass:\n" + output)
        print("the unchanged copy passes", flush=True)
        for target, test, fault, file, changes, expected in faults:
            fresh_copy(copy)
            path = copy / "src" / file
            text = path.read_text()
            for old, new in changes:
                assert text.count(old) == 1, f"{fault}: the text occurs {text.count(old)} times: {old}"
                text = text.replace(old, new)
            path.write_text(text)
            code, output = cargo(copy, "--no-run", "--test", target)
            if code != 0:
                sys.exit(f"{fault}: the changed copy does not compile:\n{output}")
            code, output = cargo(copy, "--test", target, test)
            found = code != 0 and "test result: FAILED" in output and expected in output
            missed += not found
            print(f"{'found ' if found else 'MISSED'} {target}::{test}: {fault}", flush=True)
            if not found:
                print(output, flush=True)
    print(f"{len(faults) - missed} of {len(faults)} planted faults found")
    sys.exit(1 if missed or not faults else 0)


main()
