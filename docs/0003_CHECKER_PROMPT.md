---
title: Implementation prompt for the certificate and its checker
status: Draft
date: 2026-12-29
---

# Implementation prompt for the certificate and its checker

Implements `docs/0002`, which rests on `docs/0001`. The layout of the files byte by byte is still to be written here.

## 1. Tests of the checker

Each is first shown to fail on the planted fault.

| Test | Planted fault |
|---|---|
| **K1** Random boxes, lists and weights, with A set near the bound: at sampled placements of every accepted box the area is more than A. The area comes from separate code, and accepted boxes are counted | The second-order terms, then the rest, are left out |
| **K2** A list that winds twice is refused | Condition 3 is left out |
| **K3** A list that turns back inside the box is refused | Condition 2 is tested only at the centre |
| **K4** A certificate with one byte changed, a part missing, bytes left over, or weights adding to 2^16 − 1 is refused, or every box it closes passes K1 | Each test is left out in turn |
| **K5** Sine and cosine agree with a 60-digit calculation to within κ | One Taylor term is left out |
| **K6** A start with U_b too small is refused | The test is left out |

## 2. The search

It closes a box only at A + 10^-9, with weights already rounded to units of 2^-16 (`spikes/0003-certificate`), so that the checker's
rounding does not refuse it.

## 3. Steps

| Step | Shows | If not |
|---|---|---|
| 1. The checker, passing K1 to K6 | It can refuse | Nothing else starts |
| 2. Rectangle 0.1727 at 0.1 | The published bound, with rounding covered | The gap or the layout is wrong. Mend before going on |
| 3. Rectangle 0.1454 and the square at 0.1016 | More than the published bound | As above |
| 4. Rectangles 0.1168 and 0.1777 and the square at 0.1023 | The result | If the check would take over a day, its parts are checked over several days |
