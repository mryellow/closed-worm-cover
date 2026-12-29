# Spike: which curves give the best bound

Question: over sets of three or four curves beside the disc, which gives the highest least hull area, and can the search of
`spikes/0001-sharper-bounds` still close just below it?

Answer: **rectangles of width 0.1168 and 0.1777 and the square (0.25), with the disc and the segment. The search closes at 0.1023** and
refuses 0.1024. That took about 45 minutes, so by the first row below they replace the two rectangles in the rigorous design.
Numerical evidence, not proof.

## Method

- **Curves.** Polygons of perimeter 1 with a mirror line, so that a flip is also a turn and both conventions for a cover give the same
  bound. One curve is the segment, whose symmetry lets its centre be taken in the first quadrant.
- **Choosing them.** Two nested searches. The inner one looks for the placement of least area. The outer one changes the curves to
  raise it. The inner one only finds placements, so its value is an upper estimate of what a set can give.
- **Confirming.** The branch and bound closes a target just below the estimate and refuses one just above it. Only a closed target
  counts.

## Fixed before the run

| Outcome | What follows |
|---|---|
| A set closes at 0.1015 or more within a day on this machine | It replaces the two rectangles in the design of the rigorous search |
| A set closes above 0.1011 but below 0.1015 | It is used only if it costs less than 100 times the boxes of the two rectangles |
| None | The two rectangles stay |

## Results

| Shapes with the disc and segment | Target | Outcome | Boxes | Time |
|---|---|---|---|---|
| rectangles 0.1421 and 0.2212 (spike 0001's) | 0.1011 | closed, the same tree as in 0001 | 819,617 | 16 s, 3 threads |
| rectangle 0.1454 and the square | 0.1016 | closed | 1,939,109 | 29 s |
| rectangle 0.1454 and the square | 0.1018 | refused | 3,411,325 | |
| rectangles 0.1168 and 0.1777, and the square | 0.1024 | refused, area 0.102399965 found | | |
| rectangles 0.1168 and 0.1777, and the square | 0.1023 | **closed**, starting box covered 1.000000000000 | 186,693,121 | 41 min on 10 threads, then 2 min on 8 |

- **The last row was closed in two steps.** The walk at 0.1024 closed 61,144 of its 61,148 parts before it found the placement that
  refuses it. A box closed at 0.1024 is closed at 0.1023 too, so only the other four parts were searched again.
- **0.1024 missed by 0.00000004.** Lowering the area from the refused placement gives 0.102399965 from six seeds. Everything outside
  those four parts is above 0.1024, so the best target for these shapes is just under that.
- **The tuner overrates a set.** It gave about 0.10252 for shapes next to these (`results/tune2.txt`). Its inner search missed the placement
  that the walk found, so its other values may be too high as well.

| Check | Result |
|---|---|
| Bounds against areas, on mixed shapes | Hold: at worst 6.4e-9 below the area. The four planted faults are caught (`tests/soundness.rs`) |
| Walk against `prove` | Same 819,617 boxes. 0.1012 is refused by both |
| Record of finished parts | Torn, repeated and foreign lines are handled. Two kills and a resume give the same 819,617 boxes |
| Closing left-out parts at a lower target | 323 of 64,600 parts left out at 0.1011 and closed at 0.1010: the starting box is covered exactly |
| Planted: a missing part recorded as done | Caught: `GAP`, 0.999999999767 covered |

Faults found on the way:

- **The walk went on for hours after refusing 0.1024.** Threads looked for the refusal only between parts, and a part beside the refused
  placement need not end. They now look inside parts too.
- **A gap in the cover was printed and still called closed.** It is now an error.

## How to run

```bash
cargo test --release
cargo run --release --bin spike -- prove 0.1016 r:0.1454 r:0.25
# in one step, not run at this target; about 45 minutes on 10 threads. RECORD lets it be stopped and resumed
RECORD=walk.parts FLOOR=0.1 REACH=4 cargo run --release --bin spike -- walk 0.1023 10 r:0.1168 r:0.1777 r:0.25
```

## Not covered

- Ordinary floating point is used, without directed rounding. Nothing here is a proof.
- The boxes closed in the 11-variable walk were not sampled one by one, as C5 of spike 0001 did for 8 variables.
- The record of the 0.1024 walk (2 MB) is not kept in the repo.
