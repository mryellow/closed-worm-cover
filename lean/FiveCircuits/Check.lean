module

public import FiveCircuits.Const
public import TwoCuts.Check

@[expose] public section

/-! The check of a part of the tree in whole numbers, written for the kernel (`docs/0012` §7, §8, §10). That it is right is proved in `Sound.lean`.
The sums of convexities, of widths and of the weights at the places, and the last test, are those of `TwoCuts/Check.lean`. The rows and the tree are new. -/
namespace FiveCircuits
open TwoCuts (term one Sum convs widths spread last)

/-- A branch on the way: the angle, whether the sign is minus, and the child, by the relation that it breaks: 0 W, and 1 to 5 for C₀ to C₄. -/
structure Step where
  (x : Nat) (neg : Bool) (k : Nat)
/-- The tree. A leaf has `nr` rows in `r`: 5 bits for the row in its step, 5 for the step, counted from the last one of the path, and 44 for the weight. If the step is 31, the row is one of the four ends. The rest of a leaf is as in `TwoCuts/Check.lean`.
`out` stands where the path rules out the child. The check works out whether it does. -/
inductive Tree where
  | out
  | leaf (nr r ns s nd d b w : Nat)
  | turn (x : Nat) (neg : Bool) (t0 t1 t2 t3 t4 t5 : Tree)

def three (c y d z e u : Nat) : Nat := Nat.add (term c y) (Nat.add (term d z) (term e u))
/-- The left side of a relation, for the angles y, t, p and r. -/
def left (y t p r : Nat) : Nat → Nat
  | 0 => Nat.add (term one y) (term one (Nat.add y 1152))
  | 1 => Nat.add (term one t) (term one (Nat.add t 1152))
  | 2 => three cC y cB t cA (Nat.add r 1152)
  | 3 => three cD y cB p cC (Nat.add r 1152)
  | 4 => three cD (Nat.add t 1152) cC p cB (Nat.add r 1152)
  | _ => three cB (Nat.add y 1152) cC (Nat.add t 1152) cA p
def stepLeft (x : Nat) (neg : Bool) (i : Nat) : Nat := match neg with
  | false => left x (Nat.add x 560) (Nat.add x 320) (Nat.add x 240) i
  | true => left x (Nat.add x 1744) (Nat.add x 1984) (Nat.add x 2064) i
/-- The step `n` of a path. There is none past its end, and then a row counts for nothing. -/
def nth : List Step → Nat → Option Step
  | [], _ => none
  | s :: _, 0 => some s
  | _ :: l, .succ n => nth l n

/-- Adds, `w` times, that the relation `i` is broken, or that it is not. -/
def addRel (broken : Bool) (x : Nat) (neg : Bool) (i w : Nat) (a : Sum) : Sum := match broken, a with
  | true, ⟨p, n, rp, rn, e, t⟩ => ⟨Nat.add p (Nat.mul w (stepLeft x neg i)), n, Nat.add rp (Nat.mul w (right i)), rn, Nat.add e (Nat.mul 3 w), Nat.add t w⟩
  | false, ⟨p, n, rp, rn, e, t⟩ => ⟨p, Nat.add n (Nat.mul w (stepLeft x neg i)), rp, Nat.add rn (Nat.mul w (right i)), Nat.add e (Nat.mul 3 w), Nat.add t w⟩
/-- The row 0 of a step is that the relation of its child is broken. The row i + 1 is that the relation i is not, and there is one only for a relation before that of the child. Any other row counts for nothing. -/
def addStep (j w : Nat) (a : Sum) : Option Step → Sum
  | none => a
  | some ⟨x, f, k⟩ => match j with
    | 0 => addRel true x f k w a
    | .succ i => match Nat.blt i k with | true => addRel false x f i w a | false => a
/-- At the four ends no relation before `m` is broken. The row is 4 i, and 1 more for the angle 1152, and 2 more for the sign minus. -/
def addEnd (m j w : Nat) (a : Sum) : Sum := match Nat.blt (Nat.div j 4) m with
  | true => addRel false (Nat.mul 1152 (Nat.mod j 2)) (Nat.ble 2 (Nat.mod j 4)) (Nat.div j 4) w a
  | false => a
def addRow (m : Nat) (l : List Step) (j s w : Nat) (a : Sum) : Sum := match Nat.beq s 31 with
  | true => addEnd m j w a
  | false => addStep j w a (nth l s)
noncomputable def rows (m : Nat) (l : List Step) (n : Nat) : Nat → Sum → Sum :=
  Nat.rec (fun _ a ↦ a) (fun _ k r a ↦ k (Nat.shiftRight r 54)
    (addRow m l (Nat.mod r 32) (Nat.mod (Nat.shiftRight r 5) 32) (Nat.mod (Nat.shiftRight r 10) 17592186044416) a)) n
noncomputable def leafOk (m : Nat) (l : List Step) (nr r ns s nd d b w : Nat) : Bool :=
  last (widths nd d (convs ns s (rows m l nr r ⟨0, 0, 0, 0, 0, 0⟩))) (spread b 144 w 0 0)

/-- Whether the path has a step at the angle `x` or its half turn whose child is not W. -/
def seen (x : Nat) : List Step → Bool
  | [] => false
  | ⟨y, _, k⟩ :: l => Bool.or (Bool.and (Nat.ble 1 k) (Nat.beq (Nat.mod y 1152) (Nat.mod x 1152))) (seen x l)
/-- Whether the path rules out its last step. -/
def ruled (m : Nat) : List Step → Bool
  | [] => false
  | ⟨x, _, k⟩ :: l => Bool.or (Bool.and (Nat.blt k m) (Nat.beq (Nat.mod x 1152) 0)) (Bool.and (Nat.beq k 0) (seen x l))

/-- The check of the tree below a path. The path begins with its last step. -/
noncomputable def check (m : Nat) : Tree → List Step → Bool
  | .out, l => ruled m l
  | .leaf nr r ns s nd d b w, l => leafOk m l nr r ns s nd d b w
  | .turn x f t0 t1 t2 t3 t4 t5, l => Bool.and (check m t0 (⟨x, f, 0⟩ :: l)) (Bool.and (check m t1 (⟨x, f, 1⟩ :: l)) (Bool.and (check m t2 (⟨x, f, 2⟩ :: l))
      (Bool.and (check m t3 (⟨x, f, 3⟩ :: l)) (Bool.and (check m t4 (⟨x, f, 4⟩ :: l)) (check m t5 (⟨x, f, 5⟩ :: l))))))

end FiveCircuits
