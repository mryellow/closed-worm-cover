module

@[expose] public section

/-! The whole numbers of the hexagon and of the check (`docs/0010` §3, §8). A sine is over 2^48, a length over 2^40, and the product of both over 2^88. -/

namespace TwoCuts

/-- The widths of the first two strips, and the ends of the third. -/
def W1 : Nat := 349985421446
def W2 : Nat := 404620279022
def cLo : Nat := 27487790695
def cHi : Nat := 412511084191
/-- The sine of 90, 85, 35 and 50 degrees. -/
def one : Nat := 281474976710656
def cA : Nat := 280403879444653
def cB : Nat := 161447414063692
def cC : Nat := 215622341786242
/-- The right sides of the rows. -/
def rW : Nat := 98512138350581974959128576
def rH : Nat := 113890483614376582480658432
def rV : Nat := 108374422569846669758693376
def T1 : Nat := 115669708321076268007780723
def T2 : Nat := 136041730201133765526650121
/-- The sines of 16 and 32 steps. -/
def s16 : Nat := 12277766042791
def s32 : Nat := 24532160660097
/-- What the coefficient of a place may be, and the greatest sum of h over the places. -/
def bigP : Nat := 73786976294838206464
def bigM : Nat := 25198950344049
/-- The sines of 0 to 32 steps, 48 bits each. -/
def tab : Nat := 59130171698255284425256413189295134582388068228446607243838635566549979330701027612224092649096208111030654816630809382999024939966909295966112200015101586954232152577762237593237112022996215801284988331625746422805401347978753228034426543658980641164581179965357838421444361592860121550960882914583715378016704613799704377696895913574118519177204782834985827159312171631901324626937018455942591055576452361279541923843931890540494226610668786275266791638354794758707555074048
def full : Nat := Nat.pow 2 221184
/-- `P` at each place, and 2^95 at each angle. -/
def places : Nat := Nat.mul bigP (Nat.div (Nat.sub full 1) (Nat.sub (Nat.pow 2 1536) 1))
def tops : Nat := Nat.mul (Nat.pow 2 95) (Nat.div (Nat.sub full 1) (Nat.sub (Nat.pow 2 96) 1))
end TwoCuts
