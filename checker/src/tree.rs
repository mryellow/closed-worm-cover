//! Reads a tree of docs/0003 §2 and checks every box in it.

use crate::bound::{bound, closes, Polygon};
use crate::start::{Cell, Start};
use crate::Reason;

/// The bytes of a file, read once from the first to the last.
pub struct Reader<'a> {
    bytes: &'a [u8],
    next: usize,
    /// Where the tree that is being read began.
    pub place: usize,
}

impl<'a> Reader<'a> {
    pub fn new(bytes: &'a [u8]) -> Reader<'a> {
        Reader { bytes, next: 0, place: 0 }
    }

    fn byte(&mut self) -> Result<u8, Reason> {
        let byte = *self.bytes.get(self.next).ok_or("the file ends too soon")?;
        self.next += 1;
        Ok(byte)
    }

    pub fn finish(&self) -> Result<(), Reason> {
        if self.next != self.bytes.len() {
            return Err("bytes are left over after the tree");
        }
        Ok(())
    }
}

/// Checks the tree that starts here, for the box `cell`. The box of each part named is added to `parts`, which only the file
/// `tree` has. An `Ok` means that every box under this one is closed, or is the box of a part.
pub fn check_tree(reader: &mut Reader, start: &Start, cell: &Cell, mut parts: Option<&mut Vec<Cell>>) -> Result<(), Reason> {
    // The boxes whose trees are still to be read, the next one last. It is done when there is none.
    let mut waiting = vec![cell.clone()];
    while let Some(cell) = waiting.pop() {
        reader.place = reader.next;
        let first = reader.byte()?;
        if first == 0x7F {
            parts.as_deref_mut().ok_or("a part is named inside a part")?.push(cell);
        } else if (0x81..=0xA0).contains(&first) {
            let polygons = (0x80..first).map(|_| read_polygon(reader, start)).collect::<Result<Vec<_>, _>>()?;
            if !closes(bound(start, &cell, &polygons)?, start.target) {
                return Err("the bound of a closed box is not more than A");
            }
        } else {
            let [lower, upper] = halves(&cell, usize::from(first), start)?;
            waiting.push(upper);
            waiting.push(lower); // read first, docs/0003 §2
        }
    }
    Ok(())
}

/// The halves of a box across a variable: docs/0002 §5, a halved box, and docs/0001 §7.
fn halves(cell: &Cell, variable: usize, start: &Start) -> Result<[Cell; 2], Reason> {
    if variable >= 3 * start.bodies.len() - 1 {
        return Err("a tree starts with a byte that has no meaning");
    }
    // The segment has no angle, so the variables after its x and y are one slot further on.
    let slot = if variable < 2 { variable } else { variable + 1 };
    if cell.half[slot] % 2 != 0 {
        return Err("an odd half-width is halved");
    }
    let quarter = cell.half[slot] / 2; // exact, as the half-width is even
    Ok([cell.centre[slot] - quarter, cell.centre[slot] + quarter].map(|centre| {
        let mut child = cell.clone();
        child.centre[slot] = centre;
        child.half[slot] = quarter;
        child
    }))
}

fn read_polygon(reader: &mut Reader, start: &Start) -> Result<Polygon, Reason> {
    let weight = i128::from(reader.byte()?) + 256 * i128::from(reader.byte()?) + 1;
    let count = reader.byte()?;
    if count == 0 {
        return Err("a polygon has no items");
    }
    let mut items = Vec::new();
    for _ in 0..count {
        let first = usize::from(reader.byte()?);
        if first >= 0x80 {
            let (body, vertex) = ((first - 0x80) / 4, (first - 0x80) % 4);
            if body >= start.bodies.len() || vertex >= start.bodies[body].len() {
                return Err("an item is a vertex that does not exist");
            }
            items.push((body, vertex));
        } else {
            let run = usize::from(reader.byte()?);
            if first >= 96 || !(1..=96).contains(&run) {
                return Err("an item is a run of points that does not exist");
            }
            items.extend((first..first + run).map(|point| (start.bodies.len(), point % 96)));
        }
    }
    Ok(Polygon { weight, items })
}
