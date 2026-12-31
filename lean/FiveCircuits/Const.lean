module

@[expose] public section

/-! The whole numbers of the hexagon (`docs/0012` §3, §4). A sine is over 2^48, a length over 2^40, and the product of both over 2^88. Those of the check that do not depend on the hexagon are in `TwoCuts/Const.lean`. -/

namespace FiveCircuits

/-- The widths of the two strips, and the lines of the two cuts. -/
def W1 : Nat := 350640459343
def W2 : Nat := 412246960064
def cCut : Nat := 419859907106
def dCut : Nat := 47367488690
/-- The sines of 87.5, 37.5, 50 and 12.5 degrees. -/
def cA : Nat := 281207074902576
def cB : Nat := 171351109052575
def cC : Nat := 215622341786242
def cD : Nat := 60922335292491
/-- The right sides of the relations: 0 is W, and 1 to 5 are C₀ to C₄. -/
def right : Nat → Nat
  | 0 => 98696515127384647042859008
  | 1 => 116037203483053134115241984
  | 2 => 132924817839064481367258366
  | 3 => 83091807524660387336188383
  | 4 => 82414704672282945300958902
  | _ => 118067576346145543360105056
end FiveCircuits
