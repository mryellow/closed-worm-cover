module
public import Const

@[expose] public section
/-! The check of a leaf in whole numbers, for the kernel: that of `spikes/0009-lean-two-cuts/lean/Leaf.lean`, with other steps and rows. The same as `check` in `whole.py`.
A sum of terms, a number times h at the angle y (in steps of 180/1152 degrees, mod 2304), stands in one number: 96 bits for each angle. Terms with a plus and with a minus sign are kept apart. -/
namespace Strip

/-- A branch on the way: the angle, whether the sign is minus, whether it is the half turn, and what is broken there: the circuit k = 0..4, and then the width and the circuits before k are not; or 5, the width. -/
structure Step where
  (x : Nat) (neg half : Bool) (k : Nat)
/-- `r`: `nr` rows, each 5 bits for the row in its step, 5 for the step, 44 for the weight. `s`: `ns` convexities, each 12 bits for the angle, 5 and 5 for the distances to its neighbours, 44.
`d`: `nd` widths, 7 bits for the place, 44. `w`: the weights of the convexities at the 144 places, `b` bits each, the last place first. -/
structure Leaf where
  (path : List Step) (nr r ns s nd d b w : Nat)

def term (c y : Nat) : Nat := Nat.shiftLeft c (Nat.mul 96 (Nat.mod y 2304))
def sine (k : Nat) : Nat := Nat.mod (Nat.shiftRight tab (Nat.mul 48 k)) 281474976710656

def turned (x : Nat) : Bool → Bool → Nat → Nat
  | false, false, a => Nat.add x a | false, true, a => Nat.add (Nat.add x 1152) a
  | true, false, a => Nat.sub (Nat.add x 2304) a | true, true, a => Nat.sub (Nat.add x 3456) a
def relTerms (x : Nat) (n h : Bool) : Rel → Nat
  | ⟨a, p, b, q, c, r, _⟩ => Nat.add (term p (turned x n h a)) (Nat.add (term q (turned x n h b)) (term r (turned x n h c)))
/-- The step `n` of a path. There is none past its end, and then a row counts for nothing. -/
def nth : List Step → Nat → Option Step
  | [], _ => none
  | s :: _, 0 => some s
  | _ :: l, .succ n => nth l n

/-- The sums so far: terms with plus and with minus, the right sides with plus and with minus, the errors (3 for each weight of a row, 2 for each of a convexity), and all weights. -/
structure Sum where
  (p n rp rn e t : Nat)

def plus (x : Nat) (n h : Bool) (r : Rel) (w : Nat) : Sum → Sum
  | ⟨p, m, rp, rn, e, t⟩ => ⟨Nat.add p (Nat.mul w (relTerms x n h r)), m, Nat.add rp (Nat.mul w r.z), rn, Nat.add e (Nat.mul 3 w), Nat.add t w⟩
def minus (x : Nat) (n h : Bool) (r : Rel) (w : Nat) : Sum → Sum
  | ⟨p, m, rp, rn, e, t⟩ => ⟨p, Nat.add m (Nat.mul w (relTerms x n h r)), rp, Nat.add rn (Nat.mul w r.z), Nat.add e (Nat.mul 3 w), Nat.add t w⟩
/-- Row 0 is what is broken at the step. Row i + 1 is that the relation i is not: only for a circuit before k, or the width. -/
def addStep (j w : Nat) (a : Sum) : Option Step → Sum
  | none => a
  | some ⟨x, n, h, k⟩ => match j with
    | 0 => plus x n h (rel k) w a
    | .succ i => match Bool.and (Nat.blt k 5) (Bool.or (Nat.blt i k) (Nat.beq i 5)) with | true => minus x n h (rel i) w a | false => a
/-- At the four ends, the circuits before that of the first step are not broken. -/
def addEnd (j w : Nat) (a : Sum) : Option Step → Sum
  | none => a
  | some ⟨_, _, _, k⟩ => match Bool.and (Nat.blt k 5) (Nat.blt (Nat.div j 4) k) with
    | true => minus 0 (Nat.ble 2 (Nat.mod j 4)) (Nat.beq (Nat.mod j 2) 1) (rel (Nat.div j 4)) w a | false => a
def addRow (path : List Step) (j s w : Nat) (a : Sum) : Sum := match Nat.beq s 31 with
  | true => addEnd j w a (nth path 0)
  | false => addStep j w a (nth path s)
noncomputable def rows (path : List Step) (n : Nat) : Nat → Sum → Sum :=
  Nat.rec (fun _ a ↦ a) (fun _ k r a ↦ k (Nat.shiftRight r 54)
    (addRow path (Nat.mod r 32) (Nat.mod (Nat.shiftRight r 5) 32) (Nat.mod (Nat.shiftRight r 10) 17592186044416) a)) n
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

end Strip
