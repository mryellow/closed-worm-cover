//! check <directory> [threads]. The last line and the exit code are those of docs/0003 R1.
#![forbid(unsafe_code)]

use check::certificate::check;
use check::number::ONE;
use check::start::Start;
use std::panic::catch_unwind;
use std::path::Path;
use std::process::ExitCode;

fn run() -> Result<Start, String> {
    let arguments: Vec<String> = std::env::args().skip(1).collect();
    let (directory, threads) = match &arguments[..] {
        [directory] => (directory, Ok(1)),
        [directory, threads] => (directory, threads.parse()),
        _ => return Err("usage: check <directory> [threads]".to_string()),
    };
    match threads {
        Ok(threads @ 1..=1024) => check(Path::new(directory), threads).map_err(|refusal| refusal.to_string()),
        _ => Err("the number of threads is not from 1 to 1024".to_string()),
    }
}

fn main() -> ExitCode {
    let refusal = match catch_unwind(run) {
        Ok(Ok(start)) => {
            // The value of A is cut, so rounded down.
            let decimals = start.target * 10_000_000_000 / ONE;
            println!(
                "ACCEPTED: every convex cover of the closed curves of length 1 has area more than {}/2^40 = 0.{decimals:010}.., \
                 by the disc, the segment, and the rectangles with half-sides a and 2^38 - a for a = {:?}, over 2^40",
                start.target, start.half_sides
            );
            return ExitCode::SUCCESS;
        }
        Ok(Err(refusal)) => refusal,
        Err(_) => "a panic, described on the error stream".to_string(),
    };
    println!("REFUSED: {refusal}");
    ExitCode::FAILURE
}
