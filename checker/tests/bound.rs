//! K1, K2 and K3 of docs/0003 §4: the bound of a closed box against areas from separate code.
mod common;

use check::bound::{bound, closes, Polygon, WHOLE};
use check::number::ONE;
use check::start::{Cell, Start, SLOTS};
use common::*;

/// One to three random rectangles, with an A so small that any U passes.
fn random_start(rng: &mut Rng) -> Start {
    let mut head = format!("cover-certificate 1\nA 1\nsegment {}\n", units(0.3) / 2 * 2);
    for _ in 0..1 + rng.below(3) {
        let a = if rng.below(4) == 0 { ONE / 8 } else { units(rng.between(0.01, 0.24)) };
        head += &format!("rectangle {a} {}\n", units(0.3));
    }
    start(&head)
}

/// A random box in the starting box, in which each variable has a width with chance `active`.
fn random_cell(rng: &mut Rng, start: &Start, width: f64, active: f64) -> Cell {
    let mut cell = start.cell.clone();
    for i in 0..SLOTS {
        cell.centre[i] += (rng.between(-1.0, 1.0) * start.cell.half[i] as f64) as i128;
        let wide = rng.unit() < active && start.cell.half[i] > 0;
        let scale = if i % 3 == 2 { 4.0 } else { 1.0 };
        cell.half[i] = if wide { units(width * scale * rng.between(0.2, 1.0)) } else { 0 };
    }
    cell
}

fn corner(rng: &mut Rng, cell: &Cell) -> [f64; SLOTS] {
    std::array::from_fn(|i| real(cell.centre[i] + if rng.below(2) == 0 { cell.half[i] } else { -cell.half[i] }))
}

fn inside(rng: &mut Rng, cell: &Cell) -> [f64; SLOTS] {
    std::array::from_fn(|i| real(cell.centre[i]) + real(cell.half[i]) * rng.between(-1.0, 1.0))
}

fn points(start: &Start, cell: &Cell, items: &[Item], place: &[f64; SLOTS]) -> Vec<P> {
    items.iter().map(|&item| rounded_vertex(start, cell, item, place)).collect()
}

fn weighted_area(start: &Start, cell: &Cell, polygons: &[Polygon], place: &[f64; SLOTS]) -> f64 {
    polygons.iter().map(|k| k.weight as f64 / WHOLE as f64 * area(&points(start, cell, &k.items, place))).sum()
}

/// From a corner of the box, goes to the neighbouring corner while that makes the area of the lists less.
fn descend(start: &Start, cell: &Cell, polygons: &[Polygon], mut place: [f64; SLOTS]) -> [f64; SLOTS] {
    let mut least = weighted_area(start, cell, polygons, &place);
    loop {
        let before = least;
        for i in (0..SLOTS).filter(|&i| cell.half[i] > 0) {
            let old = place[i];
            place[i] = 2.0 * real(cell.centre[i]) - old;
            let found = weighted_area(start, cell, polygons, &place);
            if found < least {
                least = found;
            } else {
                place[i] = old;
            }
        }
        if least == before {
            return place;
        }
    }
}

#[test]
fn k1_the_bound_is_below_the_areas() {
    let mut rng = Rng(1);
    let (mut accepted, mut compared, mut averaged) = (0, 0, 0);
    for round in 0..12_000 {
        let start = random_start(&mut rng);
        let width = 0.06 * 0.5f64.powi(round % 6);
        let active = [0.15, 0.3, 1.0][rng.below(3)];
        let cell = random_cell(&mut rng, &start, width, active);
        let mut left = WHOLE;
        let mut polygons = Vec::new();
        while left > 0 {
            let place = if polygons.is_empty() { centre(&cell) } else { corner(&mut rng, &cell) };
            let mut items = hull_items(&start, &place);
            // A list need not be the hull's.
            for _ in 0..rng.below(4) {
                items.remove(rng.below(items.len()));
            }
            let weight = if polygons.len() == 3 || rng.below(3) == 0 { left } else { 1 + rng.below(left as usize) as i128 };
            left -= weight;
            polygons.push(Polygon { weight, items });
        }
        let Ok(bound) = bound(&start, &cell, &polygons) else { continue };
        // The greatest A at which the box closes.
        let mut target = bound / (2 * WHOLE * ONE) + 1;
        while !closes(bound, target) {
            target -= 1;
        }
        assert!(closes(bound, target) && !closes(bound, target + 1));
        accepted += 1;
        averaged += usize::from(polygons.len() > 1);
        let mut places = vec![centre(&cell), inside(&mut rng, &cell), inside(&mut rng, &cell)];
        for _ in 0..3 {
            let from = corner(&mut rng, &cell);
            places.push(descend(&start, &cell, &polygons, from));
        }
        for place in places {
            let lists = weighted_area(&start, &cell, &polygons, &place);
            assert!(lists > real(target), "above the area of the lists: A = {}, area {lists}", real(target));
            let hull = true_hull_area(&start, &place);
            assert!(hull > real(target), "above the area of the hull: A = {}, area {hull}", real(target));
            compared += 2;
        }
    }
    println!("K1: {accepted} boxes accepted, {averaged} of them with several lists, {compared} areas compared");
    assert!(averaged > 1000 && accepted - averaged > 1000 && compared == 12 * accepted);
}

#[test]
fn k2_a_list_that_winds_twice_is_refused() {
    let mut rng = Rng(2);
    let mut compared = 0;
    for _ in 0..500 {
        let start = random_start(&mut rng);
        let cell = random_cell(&mut rng, &start, 0.0005, 1.0);
        let once = hull_items(&start, &centre(&cell));
        let twice = [&once[..], &once[..]].concat();
        if bound(&start, &cell, &[Polygon { weight: WHOLE, items: once }]).is_err() {
            continue;
        }
        let result = bound(&start, &cell, &[Polygon { weight: WHOLE, items: twice }]);
        assert!(result.is_err(), "accepted: a list that winds twice");
        assert_eq!(result, Err("a list does not wind once round the origin"));
        compared += 1;
    }
    println!("K2: {compared} lists");
    assert!(compared > 100);
}

#[test]
fn k3_a_product_that_changes_sign_in_the_box_is_refused() {
    let mut rng = Rng(3);
    let mut compared = 0;
    for _ in 0..3000 {
        let start = random_start(&mut rng);
        let cell = random_cell(&mut rng, &start, 0.05, 1.0);
        let items = hull_items(&start, &centre(&cell));
        let least = |place: &[f64; SLOTS]| {
            let at = points(&start, &cell, &items, place);
            (0..at.len()).map(|i| area(&[(0.0, 0.0), at[i], at[(i + 1) % at.len()]])).fold(f64::MAX, f64::min)
        };
        if least(&centre(&cell)) < 1e-9 || (0..20).all(|_| least(&corner(&mut rng, &cell)) > -1e-9) {
            continue;
        }
        let result = bound(&start, &cell, &[Polygon { weight: WHOLE, items }]);
        assert!(result.is_err(), "accepted: a product that is positive only at the centre");
        assert_eq!(result, Err("a product of a list is not positive over the box"));
        compared += 1;
    }
    println!("K3: {compared} lists");
    assert!(compared > 100);
}
