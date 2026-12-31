module
public import Const

@[expose] public section
/-! The check of a leaf in whole numbers, for the kernel. The same steps as `check` in `whole.py`.
A sum of terms, a number times h at the angle y (in steps of 180/1152 degrees, mod 2304), stands in one number: 96 bits for each angle. Terms with a plus and with a minus sign are kept apart. -/
namespace Cut.Leaf

/-- A branch on the way: the angle, whether the sign is minus, and the child: 0 W, 1 H, 2 V, 3 D, 4 X, 5 Y. -/
structure Step where
  (x : Nat) (neg : Bool) (k : Nat)
/-- `r`: `nr` rows, each 3 bits for the row in its step, 5 for the step, 44 for the weight. `s`: `ns` convexities, each 12 bits for the angle, 5 and 5 for the distances to its neighbours, 44.
`d`: `nd` widths, 7 bits for the place, 44. `w`: the weights of the convexities at the 144 places, `b` bits each, the last place first. -/
structure Leaf where
  (path : List Step) (nr r ns s nd d b w : Nat)

def term (c y : Nat) : Nat := Nat.shiftLeft c (Nat.mul 96 (Nat.mod y 2304))
def sine (k : Nat) : Nat := Nat.mod (Nat.shiftRight tab (Nat.mul 48 k)) 281474976710656

/-- The terms of a relation, for the angles x, t and p of the first side, the second and the cut: 0 W, 1 H, 2 V, 3 the first cut at x, 4 the first cut at the half turn. -/
def terms (x t p : Nat) : Nat → Nat
  | 0 => Nat.add (term one x) (term one (Nat.add x 1152))
  | 1 => Nat.add (term one t) (term one (Nat.add t 1152))
  | 2 => Nat.add (term one p) (term one (Nat.add p 1152))
  | 3 => Nat.add (term cA p) (Nat.add (term cB (Nat.add x 1152)) (term cC (Nat.add t 1152)))
  | _ => Nat.add (term cA (Nat.add p 1152)) (Nat.add (term cB x) (term cC t))
/-- That W, H or V fails. An `i` over 2 counts as 2, so that no other relation can be named. -/
def no : Nat → Bool × Nat × Nat
  | 0 => (false, 0, rW) | 1 => (false, 1, rH) | _ => (false, 2, rV)
/-- The row `j` of the child `k`: with a plus sign or not, the relation, the right side. -/
def row (k j : Nat) : Bool × Nat × Nat := match k with
  | 0 => (true, 0, rW)
  | 1 => match j with | 0 => (true, 1, rH) | _ => (false, 0, rW)
  | 2 => match j with | 0 => (true, 2, rV) | 1 => (false, 0, rW) | _ => (false, 1, rH)
  | 3 => match j with | 0 => (true, 3, T1) | 1 => (true, 4, T1) | .succ (.succ i) => no i
  | 4 => match j with | 0 => (true, 3, T2) | 1 => (false, 4, T1) | .succ (.succ i) => no i
  | _ => match j with | 0 => (true, 4, T2) | 1 => (false, 3, T1) | .succ (.succ i) => no i
def stepTerms (s : Step) (i : Nat) : Nat := match s.neg with
  | false => terms s.x (Nat.add s.x 544) (Nat.add s.x 320) i
  | true => terms s.x (Nat.add s.x 1760) (Nat.add s.x 1984) i
/-- The step `n` of a path. There is none past its end, and then a row counts for nothing. -/
def nth : List Step → Nat → Option Step
  | [], _ => none
  | s :: _, 0 => some s
  | _ :: l, .succ n => nth l n

/-- The sums so far: terms with plus and with minus, the right sides with plus and with minus, the errors (3 for each weight of a row, 2 for each of a convexity), and all weights. -/
structure Sum where
  (p n rp rn e t : Nat)

def addRow (q : Bool × Nat × Nat) (s : Step) (w : Nat) (a : Sum) : Sum := match q, a with
  | (true, i, z), ⟨p, n, rp, rn, e, t⟩ => ⟨Nat.add p (Nat.mul w (stepTerms s i)), n, Nat.add rp (Nat.mul w z), rn, Nat.add e (Nat.mul 3 w), Nat.add t w⟩
  | (false, i, z), ⟨p, n, rp, rn, e, t⟩ => ⟨p, Nat.add n (Nat.mul w (stepTerms s i)), rp, Nat.add rn (Nat.mul w z), Nat.add e (Nat.mul 3 w), Nat.add t w⟩
def addStep (j w : Nat) (a : Sum) : Option Step → Sum
  | none => a
  | some s => addRow (row s.k j) s w a
noncomputable def rows (path : List Step) (n : Nat) : Nat → Sum → Sum :=
  Nat.rec (fun _ a ↦ a) (fun _ k r a ↦ k (Nat.shiftRight r 52)
    (addStep (Nat.mod r 8) (Nat.mod (Nat.shiftRight r 8) 17592186044416) a (nth path (Nat.mod (Nat.shiftRight r 3) 32)))) n
/-- The table of sines ends at 32 steps. With neighbours further apart than that, the sum is spoilt so that the leaf fails. -/
def addConv (y a b w : Nat) : Sum → Sum
  | ⟨p, n, rp, rn, e, t⟩ => match Nat.ble (Nat.add a b) 32 with
    | false => ⟨p, n, rp, rn, e, 70368744177664⟩
    | true => ⟨Nat.add p (Nat.add (term (Nat.mul w (sine b)) (Nat.sub (Nat.add y 2304) a)) (term (Nat.mul w (sine a)) (Nat.add y b))),
      Nat.add n (term (Nat.mul w (sine (Nat.add a b))) y), rp, rn, Nat.add e (Nat.mul 2 w), Nat.add t w⟩
noncomputable def convs (n : Nat) : Nat → Sum → Sum :=
  Nat.rec (fun _ a ↦ a) (fun _ k r a ↦ k (Nat.shiftRight r 66)
    (addConv (Nat.mod r 4096) (Nat.mod (Nat.shiftRight r 12) 32) (Nat.mod (Nat.shiftRight r 17) 32) (Nat.mod (Nat.shiftRight r 22) 17592186044416) a)) n
def addWidth (j w : Nat) : Sum → Sum
  | ⟨p, n, rp, rn, e, t⟩ => ⟨Nat.add p (Nat.add (term (Nat.mul w one) (Nat.mul 16 j)) (term (Nat.mul w one) (Nat.add (Nat.mul 16 j) 1152))),
      Nat.add n (Nat.add (term (Nat.mul w one) 0) (term (Nat.mul w one) 1152)), rp, rn, e, Nat.add t w⟩
noncomputable def widths (n : Nat) : Nat → Sum → Sum :=
  Nat.rec (fun _ a ↦ a) (fun _ k r a ↦ k (Nat.shiftRight r 51) (addWidth (Nat.mod r 128) (Nat.mod (Nat.shiftRight r 7) 17592186044416) a)) n
/-- Spreads `n` numbers of `b` bits over the places, and adds them up. -/
noncomputable def spread (b n : Nat) : Nat → Nat → Nat → Nat × Nat :=
  Nat.rec (fun _ e t ↦ (e, t)) (fun _ k w e t ↦ k (Nat.shiftRight w b) (Nat.add (Nat.shiftLeft e 1536) (Nat.mod w (Nat.pow 2 b))) (Nat.add t (Nat.mod w (Nat.pow 2 b)))) n
/-- Takes the angles mod 2304. -/
def fold (p : Nat) : Nat := Nat.add (Nat.mod p full) (Nat.shiftRight p 221184)

/-- At each angle: plus is at most minus, and `P` more at a place. With 2^95 added, the top bit of each angle has to be left. -/
def below (p n : Nat) : Bool := Nat.beq (Nat.land (Nat.sub (Nat.add n (Nat.add places tops)) p) tops) tops
/-- The convexity at the place j has the terms j - 1, j and j + 1. Here j - 1 stands at j + 143. -/
def last (a : Sum) : Nat × Nat → Bool
  | (E, t) => Bool.and (Nat.blt (Nat.add a.t t) 70368744177664)
    (Bool.and (below (fold (Nat.add a.p (Nat.add (Nat.mul s16 (Nat.shiftLeft E 219648)) (Nat.mul s16 (Nat.shiftLeft E 1536))))) (fold (Nat.add a.n (Nat.mul s32 E))))
      (Nat.blt (Nat.add (Nat.add a.rn (Nat.shiftLeft (Nat.add a.e (Nat.mul 2 t)) 40)) (Nat.mul bigP bigM)) a.rp))
noncomputable def check (l : Leaf) : Bool :=
  last (widths l.nd l.d (convs l.ns l.s (rows l.path l.nr l.r ⟨0, 0, 0, 0, 0, 0⟩))) (spread l.b 144 l.w 0 0)
noncomputable def checkAll (n : Nat) (l : List Leaf) : Bool := Nat.beq (List.rec 0 (fun _ _ k ↦ Nat.succ k) l) n && List.rec true (fun a _ k ↦ Bool.and (check a) k) l

end Cut.Leaf
