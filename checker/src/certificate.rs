//! Checks a whole certificate: every file of the directory, docs/0002 §5 and docs/0003 §2 and §3.

use crate::start::{read_head, read_table, Cell, Start};
use crate::tree::{check_tree, Reader};
use crate::Reason;
use std::collections::HashSet;
use std::ffi::OsString;
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::path::Path;
use std::sync::Mutex;
use std::{fmt, fs, thread};

#[derive(Debug)]
pub struct Refusal {
    pub reason: Reason,
    pub file: String,
    pub place: Option<usize>,
}

impl fmt::Display for Refusal {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(f, "{}, in {}", self.reason, self.file)?;
        self.place.map_or(Ok(()), |place| write!(f, ", in the tree that starts at byte {place}"))
    }
}

fn refuse(reason: Reason, file: &str) -> Refusal {
    Refusal { reason, file: file.to_string(), place: None }
}

/// An `Ok` means that `tree` and every part were read to the end and accepted, so that by docs/0001 §7 every convex cover has
/// area more than the target.
pub fn check(directory: &Path, threads: usize) -> Result<Start, Refusal> {
    let disc = read_table(include_str!("../disc96.txt")).map_err(|reason| refuse(reason, "disc96.txt"))?;
    let head = fs::read_to_string(directory.join("head")).map_err(|_| refuse("the file cannot be read", "head"))?;
    let start = read_head(&head, disc).map_err(|reason| refuse(reason, "head"))?;
    let mut parts = Vec::new();
    check_file(directory, "tree", &start, &start.cell, Some(&mut parts))?;
    test_names(directory, parts.len())?;

    let queue = Mutex::new(parts.iter().enumerate());
    let take = || queue.lock().expect("a thread panicked").next();
    let work = || {
        let mut accepted = 0;
        while let Some((n, cell)) = take() {
            if let Err(refusal) = check_file(directory, &format!("part-{n}"), &start, cell, None) {
                while take().is_some() {} // the other threads need not go on
                return Err(refusal);
            }
            accepted += 1;
        }
        Ok(accepted)
    };
    let results: Vec<Result<usize, Refusal>> = thread::scope(|scope| {
        let workers: Vec<_> = (0..threads).map(|_| scope.spawn(work)).collect();
        // A panic of a thread goes on here, and `main` refuses.
        workers.into_iter().map(|worker| worker.join().expect("a thread panicked")).collect()
    });
    let mut accepted = 0;
    for result in results {
        accepted += result?;
    }
    if accepted != parts.len() {
        return Err(refuse("not every part was checked", "tree"));
    }
    Ok(start)
}

/// Checks one file that holds a tree, from its first byte to its last. A panic, such as an overflow, is a refusal.
fn check_file(directory: &Path, file: &str, start: &Start, cell: &Cell, parts: Option<&mut Vec<Cell>>) -> Result<(), Refusal> {
    let bytes = fs::read(directory.join(file)).map_err(|_| refuse("the file cannot be read", file))?;
    let mut reader = Reader::new(&bytes);
    let result = catch_unwind(AssertUnwindSafe(|| {
        check_tree(&mut reader, start, cell, parts)?;
        reader.finish()
    }));
    let result = result.unwrap_or(Err("an overflow or another panic, described on the error stream"));
    result.map_err(|reason| Refusal { place: Some(reader.place), ..refuse(reason, file) })
}

/// Refuses a directory that holds anything but the files that the certificate names. A named file that is missing is refused
/// where it is read.
fn test_names(directory: &Path, parts: usize) -> Result<(), Refusal> {
    let mut named: HashSet<OsString> = (0..parts).map(|n| format!("part-{n}").into()).collect();
    named.extend(["head".into(), "tree".into()]);
    for entry in fs::read_dir(directory).map_err(|_| refuse("the directory cannot be read", "."))? {
        let name = entry.map_err(|_| refuse("the directory cannot be read", "."))?.file_name();
        if !named.contains(&name) {
            return Err(refuse("the certificate does not name this file", &name.to_string_lossy()));
        }
    }
    Ok(())
}
