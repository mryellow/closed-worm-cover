//! Not a test of the checker: writes a larger certificate for timing. Run with --ignored, and with SPEED_A set to A in units of 1e-5.
mod common;
use check::bound::{bound, Polygon};
use check::number::ONE;
use check::start::SLOTS;
use common::*;

#[test]
#[ignore]
fn write_a_larger_certificate() {
    let a: i128 = std::env::var("SPEED_A").unwrap_or("9000".into()).parse().unwrap();
    let reach: f64 = std::env::var("SPEED_U").unwrap_or("0.2".into()).parse().unwrap();
    let target = a * ONE / 100_000 + 1;
    let u = units(reach) / (1 << 20) * (1 << 20);
    let head = format!("cover-certificate 1\nA {target}\nsegment {u}\nrectangle {} {u}\n", units(0.08635));
    let mut builder = Builder::new(&head, target + ONE / 100_000, 10);
    let clock = std::time::Instant::now();
    builder.build();
    let path = directory("speed");
    write_certificate(&path, &head, &builder.tree, &builder.parts);
    println!("{} closed boxes, {} parts, {:?}, {}", builder.closed, builder.parts.len(), clock.elapsed(), path.display());
}


#[test]
#[ignore]
fn time_a_box_of_three_rectangles() {
    let u = units(0.27) / 2 * 2;
    let sides = [units(0.0584), units(0.08885), ONE / 8];
    let mut head = format!("cover-certificate 1\nA {}\nsegment {u}\n", units(0.09));
    sides.iter().for_each(|a| head += &format!("rectangle {a} {u}\n"));
    let start = start(&head);
    let (mut rng, mut boxes, mut accepted) = (Rng(9), 0, 0);
    let mut time = std::time::Duration::ZERO;
    for _ in 0..3000 {
        let mut cell = start.cell.clone();
        for i in 0..SLOTS {
            cell.centre[i] += (rng.between(-0.6, 0.6) * start.cell.half[i] as f64) as i128;
            cell.half[i] /= 256;
        }
        let items = hull_items(&start, &centre(&cell));
        let polygons: Vec<Polygon> = [20_000, 20_000, 25_536].map(|weight| Polygon { weight, items: items.clone() }).into();
        let clock = std::time::Instant::now();
        accepted += usize::from(bound(&start, &cell, &polygons).is_ok());
        time += clock.elapsed();
        boxes += 1;
    }
    println!("{accepted} of {boxes} boxes give a bound, {:?} for each box", time / boxes);
}
