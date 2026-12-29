//! The bound on a closed box: docs/0002 §5 and docs/0001 §4 to §6 and §8.
//! Areas are doubled and gradients and second derivatives are exact, so that rounding is met only where a size is taken.

use crate::number::{cos_sin, divide_up, norm_up, times_up, turn, Point, ONE};
use crate::start::{Cell, Start, SLOTS};
use crate::Reason;

/// The weights of a closed box add to this.
pub const WHOLE: i128 = 1 << 16;
/// ε of docs/0002 §3.
const EPSILON: i128 = 2;

/// A list of docs/0001 §4 with its weight. An item is a body and the number of its vertex.
pub struct Polygon {
    pub weight: i128,
    pub items: Vec<(usize, usize)>,
}

/// A body at the centre of a box. The names in the comments are those of docs/0001 §4 and §5; sizes are fine lengths.
pub struct Placed {
    t: Point,
    /// |τ| + |t|η, for the change of a product of two vertices of this body, rounded up.
    change: i128,
    /// |t|η³/6 + |τ|η²/2, for the rest of such a product, rounded up.
    rest: i128,
    pub vertices: Vec<Vertex>,
}

pub struct Vertex {
    /// ṽ, the vertex as turned at the centre.
    pub v: Point,
    /// p = t + ṽ.
    p: Point,
    /// |p|, rounded up.
    size: i128,
    /// |τ| + η|v|, which is d of docs/0001 §4 and ℓ of §5, rounded up.
    moves: i128,
    /// η²|v|/2, rounded up.
    second: i128,
    /// η³|v|/6, rounded up.
    third: i128,
}

/// η·size, η²·size/2 and η³·size/6, each rounded up.
fn turned_sizes(size: i128, eta: i128) -> (i128, i128, i128) {
    let once = times_up(size, eta); // up
    let twice = times_up(once, eta); // up
    (once, divide_up(twice, 2), divide_up(times_up(twice, eta), 6)) // up
}

impl Placed {
    pub fn new(centre: [i128; 3], half: [i128; 3], shape: &[Point]) -> Placed {
        let t = Point { x: centre[0], y: centre[1] };
        let tau = norm_up(Point { x: half[0], y: half[1] }); // |τ|, up
        let eta = half[2];
        let turned = cos_sin(centre[2]);
        let vertices = shape.iter().map(|corner| {
            let v = turn(*corner, turned);
            let (once, second, third) = turned_sizes(norm_up(v), eta); // up
            Vertex { v, p: t + v, size: norm_up(t + v), moves: tau + once, second, third }
        });
        let (t_once, _, t_third) = turned_sizes(norm_up(t), eta); // up
        let (_, tau_second, _) = turned_sizes(tau, eta); // up
        Placed { t, change: tau + t_once, rest: t_third + tau_second, vertices: vertices.collect() }
    }
}

/// Twice the P of docs/0001 §5 for one list, at the centre and as it changes. All are in units of 2^-80, for a change of the
/// variables counted in the unit 1, and all but `rests` are exact.
struct Expansion {
    centre: i128,
    gradient: [i128; SLOTS],
    /// Second derivatives, for i <= j: Q_ij where i < j, and twice Q_ii.
    second: [[i128; SLOTS]; SLOTS],
    /// The sum of the rests, rounded up.
    rests: i128,
}

/// Tests conditions 2 and 3 of docs/0002 §5 for a list, and expands it.
fn expand(placed: &[&Placed], items: &[(usize, usize)]) -> Result<Expansion, Reason> {
    let mut centre = 0;
    let mut gradient = [0; SLOTS];
    let mut second = [[0; SLOTS]; SLOTS];
    let mut rests = 0; // in units of 2^-120
    let mut windings = 0;
    for (i, &(a, vertex_a)) in items.iter().enumerate() {
        let (b, vertex_b) = items[(i + 1) % items.len()];
        let (from, to) = (&placed[a].vertices[vertex_a], &placed[b].vertices[vertex_b]);
        let (p, q, v, s) = (from.p, to.p, from.v, to.v);
        let (ax, ay, a_turn) = (3 * a, 3 * a + 1, 3 * a + 2);
        let (bx, by, b_turn) = (3 * b, 3 * b + 1, 3 * b + 2);
        let change; // of p × q over the box, docs/0001 §4, in units of 2^-120
        if a == b {
            // docs/0001 §5, one body: τ × u + φ t·u + φ τ·u − ½φ² t × u.
            let (t, u) = (placed[a].t, s - v);
            let size = norm_up(u); // up
            change = size * placed[a].change;
            rests += size * placed[a].rest;
            gradient[ax] += u.y * ONE;
            gradient[ay] -= u.x * ONE;
            gradient[a_turn] += t.dot(u);
            second[ax][a_turn] += u.x * ONE;
            second[ay][a_turn] += u.y * ONE;
            second[a_turn][a_turn] -= t.cross(u);
        } else {
            change = from.size * to.moves + to.size * from.moves + from.moves * to.moves;
            rests += from.size * to.third + to.size * from.third;
            rests += from.moves * to.second + to.moves * from.second + from.second * to.second;
            // docs/0001 §5, different bodies, first order: τ_a × q − φ_a q·v + p × τ_b + φ_b p·s.
            gradient[ax] += q.y * ONE;
            gradient[ay] -= q.x * ONE;
            gradient[a_turn] -= q.dot(v);
            gradient[bx] -= p.y * ONE;
            gradient[by] += p.x * ONE;
            gradient[b_turn] += p.dot(s);
            // Second order: τ_a × τ_b + φ_b τ_a·s − φ_a v·τ_b + φ_a φ_b v × s − ½φ_a² v × q − ½φ_b² p × s.
            let mut add = |i: usize, j: usize, value: i128| second[i.min(j)][i.max(j)] += value;
            add(ax, by, ONE * ONE);
            add(ay, bx, -ONE * ONE);
            add(ax, b_turn, s.x * ONE);
            add(ay, b_turn, s.y * ONE);
            add(bx, a_turn, -v.x * ONE);
            add(by, a_turn, -v.y * ONE);
            add(a_turn, b_turn, v.cross(s));
            add(a_turn, a_turn, -v.cross(q));
            add(b_turn, b_turn, -p.cross(s));
        }
        // Condition 2. The product is exact and the change is rounded up.
        if p.cross(q) * ONE <= change {
            return Err("a product of a list is not positive over the box");
        }
        centre += p.cross(q);
        if p.y < 0 && 0 <= q.y {
            windings += 1;
        }
    }
    // Condition 3.
    if windings != 1 {
        return Err("a list does not wind once round the origin");
    }
    Ok(Expansion { centre, gradient, second, rests: divide_up(rests, ONE) }) // up
}

/// Twice ρ of docs/0001 §5, rounded up.
fn loss_up(list: &Expansion, half: &[i128; SLOTS]) -> i128 {
    let mut loss = list.rests;
    for i in 0..SLOTS {
        let bend = (-list.second[i][i]).max(0);
        loss += divide_up(times_up(times_up(bend, half[i]), half[i]), 2); // up
        for j in i + 1..SLOTS {
            loss += times_up(times_up(list.second[i][j].abs(), half[i]), half[j]); // up
        }
    }
    loss
}

/// The bound of docs/0001 §6 for the rounded bodies, rounded down, after the tests 1 to 3 of docs/0002 §5.
/// It is in units of 2^-80 / (2 WHOLE), since areas are doubled and weights are not divided by WHOLE.
pub fn bound(start: &Start, cell: &Cell, polygons: &[Polygon]) -> Result<i128, Reason> {
    // Condition 1. No weight is 0, because the file holds the weight less 1.
    if polygons.iter().map(|polygon| polygon.weight).sum::<i128>() != WHOLE {
        return Err("the weights do not add to 2^16");
    }
    let at = |all: &[i128; SLOTS], b: usize| [all[3 * b], all[3 * b + 1], all[3 * b + 2]];
    let bodies = start.bodies.iter().enumerate();
    let moving: Vec<Placed> = bodies.map(|(b, shape)| Placed::new(at(&cell.centre, b), at(&cell.half, b), shape)).collect();
    let placed: Vec<&Placed> = moving.iter().chain([&start.disc]).collect();

    let mut total = 0;
    let mut gradient = [0; SLOTS];
    for polygon in polygons {
        let list = expand(&placed, &polygon.items)?;
        total += polygon.weight * (list.centre - loss_up(&list, &cell.half)); // down, as the loss is up
        for i in 0..SLOTS {
            gradient[i] += polygon.weight * list.gradient[i];
        }
    }
    for i in 0..SLOTS {
        total -= times_up(gradient[i].abs(), cell.half[i]); // down, as what is taken away is up
    }
    Ok(total)
}

/// Condition 4 of docs/0002 §5: whether the bound, less 4ε + 4ε², is more than A. This is exact.
pub fn closes(bound: i128, target: i128) -> bool {
    bound > 2 * WHOLE * (target * ONE + 4 * EPSILON * ONE + 4 * EPSILON * EPSILON)
}
