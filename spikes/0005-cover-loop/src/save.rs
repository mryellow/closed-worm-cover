//! Saving, so that a run that is killed at any moment can go on.
use std::{fs, io::Write, path::{Path, PathBuf}};
/// Writes a file so that after a crash either the old one or the whole new one is there.
pub fn keep(p: &Path, b: &[u8]) { let (d, n) = (p.parent().unwrap(), p.file_name().unwrap().to_str().unwrap()); let t = d.join(format!("new-{n}"));
    let mut f = fs::File::create(&t).unwrap(); f.write_all(b).unwrap(); f.sync_all().unwrap(); fs::rename(&t, p).unwrap(); fs::File::open(d).unwrap().sync_all().unwrap(); }
/// The state of a search, as rows of numbers. It belongs to one program file, one list of arguments (less the seconds, the first) and one setting of the environment.
pub struct Save { f: PathBuf, key: String }
impl Save {
    pub fn new(envs: &[&str]) -> Self { let a: Vec<String> = std::env::args().collect(); let exe = std::env::current_exe().unwrap(); let fnv = |b: &[u8]| b.iter().fold(0xcbf29ce484222325u64, |h, &x| (h ^ x as u64).wrapping_mul(0x100000001b3));
        let name = exe.file_name().unwrap().to_str().unwrap().to_string(); let key = format!("{name} {:016x} {:?} {:?}", fnv(&fs::read(&exe).unwrap()), &a[2..], envs.iter().map(|e| std::env::var(e).ok()).collect::<Vec<_>>());
        let d = PathBuf::from(std::env::var("STATE").unwrap_or(concat!(env!("CARGO_MANIFEST_DIR"), "/results/state").into())); fs::create_dir_all(&d).unwrap(); Save { f: d.join(format!("{name}-{:016x}", fnv(key.as_bytes()))), key } }
    pub fn read(&self) -> Option<Vec<Vec<f64>>> { let t = fs::read_to_string(&self.f).ok()?; let mut l = t.lines(); if l.next()? != self.key { return None; } println!("goes on from {}", self.f.display());
        Some(l.map(|x| x.split_whitespace().map(|y| f64::from_bits(u64::from_str_radix(y, 16).unwrap())).collect()).collect()) }
    pub fn write(&self, rows: &[Vec<f64>]) { let mut o = self.key.clone() + "\n"; for r in rows { for x in r { o += &format!("{:x} ", x.to_bits()); } o += "\n"; } keep(&self.f, o.as_bytes()); }
    pub fn done(&self) { let _ = fs::remove_file(&self.f); }
}
pub fn flat(k: &[[f64; 2]]) -> Vec<f64> { k.iter().flatten().cloned().collect() }
pub fn pairs(v: &[f64]) -> Vec<[f64; 2]> { v.chunks(2).map(|p| [p[0], p[1]]).collect() }
