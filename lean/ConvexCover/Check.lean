module

public import Mathlib.Data.Int.Init

@[expose] public section

/-!
The check of a certificate, in whole numbers, written for the kernel to evaluate. Lengths and `u` are in units of 2^-20.

The products and sums that the kernel evaluates most often are written with `Int.mul`, `Int.add` and `Int.sub` themselves, which saves it from
unfolding the notation each time.
-/

namespace ConvexCover

/-- The polynomial `(N²+u²)(a0 + a1 x + a2 y + a3 s + a4 t + a5 (x t - y s)) + (N²-u²)(b0 + b1 x + b2 y + b3 s + b4 t)
+ 2Nu(g0 + g1 x + g2 y + g3 s + g4 t)`. -/
structure F where
  (a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 g0 g1 g2 g3 g4 : Int)

/-- A box: its centre, then its half-widths. -/
structure Bx where
  (c1 c2 c3 c4 u h1 h2 h3 h4 w : Int)

def N2 : Int := 1099511627776

def ab (x : Int) : Int := x.natAbs

section
local macro_rules | `($a * $b) => `(Int.mul $a $b)
local macro_rules | `($a + $b) => `(Int.add $a $b)
local macro_rules | `($a - $b) => `(Int.sub $a $b)

def F.add (x y : F) : F :=
  ⟨x.a0 + y.a0, x.a1 + y.a1, x.a2 + y.a2, x.a3 + y.a3, x.a4 + y.a4, x.a5 + y.a5, x.b0 + y.b0, x.b1 + y.b1, x.b2 + y.b2,
   x.b3 + y.b3, x.b4 + y.b4, x.g0 + y.g0, x.g1 + y.g1, x.g2 + y.g2, x.g3 + y.g3, x.g4 + y.g4⟩

def F.smul (k : Int) (x : F) : F :=
  ⟨k * x.a0, k * x.a1, k * x.a2, k * x.a3, k * x.a4, k * x.a5, k * x.b0, k * x.b1, k * x.b2, k * x.b3, k * x.b4, k * x.g0,
   k * x.g1, k * x.g2, k * x.g3, k * x.g4⟩

/-- A lower bound over the box. -/
def F.lower (f : F) (b : Bx) : Int :=
  let uu := b.u * b.u
  let p := N2 + uu
  let q := N2 - uu
  let r := 2097152 * b.u
  let s := 2 * b.u
  let hh := b.h1 * b.h4 + b.h2 * b.h3
  let a0 := f.a0 + f.a1 * b.c1 + f.a2 * b.c2 + f.a3 * b.c3 + f.a4 * b.c4 + f.a5 * (b.c1 * b.c4 - b.c2 * b.c3)
  let a1 := f.a1 + f.a5 * b.c4
  let a2 := f.a2 - f.a5 * b.c3
  let a3 := f.a3 - f.a5 * b.c2
  let a4 := f.a4 + f.a5 * b.c1
  let b0 := f.b0 + f.b1 * b.c1 + f.b2 * b.c2 + f.b3 * b.c3 + f.b4 * b.c4
  let g0 := f.g0 + f.g1 * b.c1 + f.g2 * b.c2 + f.g3 * b.c3 + f.g4 * b.c4
  p * a0 + q * b0 + r * g0
    - (ab (p * a1 + q * f.b1 + r * f.g1) * b.h1 + ab (p * a2 + q * f.b2 + r * f.g2) * b.h2
      + ab (p * a3 + q * f.b3 + r * f.g3) * b.h3 + ab (p * a4 + q * f.b4 + r * f.g4) * b.h4 + ab (p * f.a5) * hh)
    - b.w * (ab (s * (a0 - b0) + 2097152 * g0) + ab (s * (a1 - f.b1) + 2097152 * f.g1) * b.h1
      + ab (s * (a2 - f.b2) + 2097152 * f.g2) * b.h2 + ab (s * (a3 - f.b3) + 2097152 * f.g3) * b.h3
      + ab (s * (a4 - f.b4) + 2097152 * f.g4) * b.h4 + ab (s * f.a5) * hh)
    + b.w * b.w * min 0 (a0 - b0 - (ab (a1 - f.b1) * b.h1 + ab (a2 - f.b2) * b.h2 + ab (a3 - f.b3) * b.h3
      + ab (a4 - f.b4) * b.h4 + ab f.a5 * hh))

/-- A lower bound over the box of `a0 + a1 x + a2 y`. -/
def F.plain (f : F) (b : Bx) : Int := f.a0 + f.a1 * b.c1 + f.a2 * b.c2 - (ab f.a1 * b.h1 + ab f.a2 * b.h2)

end

/-- The points of the disc: coordinates raised by 2^19, 20 bits each. -/
def tabX : Nat := 62568329907064661994403063645851201690720010110015934702038484899993905811958539228962133018994911377338520180884245223690832390925463981873210586437639147563267529949628205365956637662158186571446879194015718853407739018213622561884447044590453108491374779747263836194769212925688089431849640993753498828696611774295730819205181694212113047183530175313407721173556382038374025051296870450593591075048103008814238450330493374045345801016811371282887074023771845207704536792856884369556757522357472866235191527764283814182097819771398728512407735967629677642626263648674066893798
def tabY : Nat := 46497118185833150679849700683360566656804289898311094783363516048649740101190753795886347321813227205612287085336248477795746739877564570827023408429575724147747612597760254319268210564361408548894563330382574778755651950611577835461583496294074088214694357125329691166786831386140733716200502360874817827202042941417938655402075399723065313887018357675048722508162981280937858959742418146800838606756210026778365160317791903755364669055453583430358709625568872002868173652105037523133218085228030613162441719774614750269430975270072255109618838782433775694678899915604844085248
/-- Sums of the cross products of neighbours on the disc, twice round, 40 bits each. -/
def tabS : Nat := 28451355375533376001343345288762915710088924685866588542408818487761238778269499751447063445362190130872642576390775821665802949720911595735354439031599635026410162806602542782350980897128796527739079826887689206365542663072233106815107065377424309738495576637835341471161704511813762290816622910172404937826611323443964577853566954065969211384144842492655403405066446081013442644605072925935769337130580666177319116483448867504317421620254532296955289929734476964153511595325382943797803434776692554433192116036633092831991372940691448896071924631871409818329721175054786570331829732499537407889005389805290354909207979734260343190346058537187177592488610066670116377934110843295491591649418489555610679160194138255993900064001830930114075714489013728466089260789491842697509864158959038065436947733347044693307931767145591859873961915804675701308979997686349491723216431520733036921722481944367297721952899219520062285010658713469667892336243861393527609114684862715387585063067143684959791660008712231996265641657434776802955529783236925113420272005854486124083567135406899964293285653726088187289776103585779653409488309510471063724170935706571735368566631219463440320766765519078082050714746476688332186455130345834401260796542423127688227767208768151358439516584776824986667238468213299312177775536197131954488500922828361527802645141258316342098806641045043908651474761899599669207396668415295220972242738124507988190816123365623406373627027885408053595086149148709021190263815615264754077234699106944208686077048435780511187629678452037095183855575850386515408628868407217899726107927319174020214550557150561019972975067093204359911432264149059929398655037392086834120239438754807719215786678233788591948564919987994986733673652201407817548748235409767159811813881651385551478873106525182563038243626505627443294261065284754593094212664845024798615347363134142800221518758599419957350802334539747471053298159949604478883804721251495739712045118514200613296822693469084607025098542805443000489680854132586718621024691970599830343385358411533042635325077542358015099382702335222448466218528035889939131682912342954751739547599974860618312526239204797021409633540480788219651485084731008389512045303407855922230686571725148509139471693272398688631226393738413427736577512037075566132597142198006480783009982822066683904

/-- The place in its own body of an item: below 96 a point of the disc, 96 and 97 the segment's ends, 98 to 101 the rectangle's corners. -/
def px (i : Nat) : Int :=
  if i < 96 then ((tabX >>> (20 * i)) % 1048576 : Nat) - 524288 else if i == 96 then 262144 else if i == 97 then -262144
  else if i == 98 || i == 101 then 90544 else -90544
def py (i : Nat) : Int :=
  if i < 96 then ((tabY >>> (20 * i)) % 1048576 : Nat) - 524288 else if i < 98 then 0 else if i < 100 then 171600 else -171600
/-- 0 for the disc, which stays, and 1 for the segment, which moves. -/
def sg (i : Nat) : Int := if i < 96 then 0 else 1
def part (i : Nat) : Int := ((tabS >>> (40 * i)) % 1099511627776 : Nat)
/-- The sum along the disc from point `i` on to point `j`. -/
def arc (i j : Nat) : Int := part (if i < j then j else j + 96) - part i

section
local macro_rules | `($a * $b) => `(Int.mul $a $b)
local macro_rules | `($a + $b) => `(Int.add $a $b)
local macro_rules | `($a - $b) => `(Int.sub $a $b)

/-- `N² + u²` times the cross product of two followed points. -/
def edge (i j : Nat) : F :=
  let x := px i; let y := py i; let z := px j; let t := py j
  if i < 98 then
    if j < 98 then
      let s := sg i; let r := sg j
      ⟨x * t - y * z, s * t - r * y, r * x - s * z, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
    else
      let s := sg i
      ⟨0, 0, 0, -y, x, s, x * t - y * z, s * t, -(s * z), 0, 0, x * z + y * t, s * z, s * t, 0, 0⟩
  else
    if j < 98 then
      let r := sg j
      ⟨0, 0, 0, t, -z, -r, x * t - y * z, -(r * y), r * x, 0, 0, -(x * z + y * t), -(r * x), -(r * y), 0, 0⟩
    else ⟨x * t - y * z, 0, 0, 0, 0, 0, 0, 0, 0, t - y, x - z, 0, 0, 0, z - x, t - y⟩

/-- `N² + u²` times the height of an item at the centre of the box, for an item on the rectangle. -/
def height (b : Bx) (i : Nat) : Int := (N2 + b.u * b.u) * b.c4 + (N2 - b.u * b.u) * py i + 2097152 * b.u * px i

end

/-- Whether an item is below the axis at the centre of the box. -/
def below (b : Bx) (i : Nat) : Bool :=
  if i < 96 then 48 < i else if i < 98 then b.c2 < 0 else height b i < 0

/-- Whether the step from `i` to `j` turns the right way all over the box. -/
def turns (b : Bx) (i j : Nat) (e : F) : Bool := if i < 98 && j < 98 then 0 < e.plain b else 0 < e.lower b

def zero : F := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- One step of a list: the sum and the count of steps up through the axis after it, or nothing if it may turn the wrong way. -/
def step (b : Bx) (i j : Nat) (k : Nat) (f : F) : Option (Nat × F) :=
  if i < 96 && j < 96 then some (if i < j then k else k + 1, { f with a0 := Int.add f.a0 (arc i j) })
  else if turns b i j (edge i j) then some (if below b i && !below b j then k + 1 else k, f.add (edge i j)) else none

/-- The rest of a list, from item `i` on and back to the item `first`. -/
def walk (b : Bx) (first : Nat) : Nat → List Nat → Nat → F → Option F
  | i, [], k, f => match step b i first k f with
    | none => none
    | some (k', f') => if k' ≤ 1 then some f' else none
  | i, j :: l, k, f => match step b i j k f with
    | none => none
    | some (k', f') => walk b first j l k' f'

/-- The weighted sum of the lists. -/
def sum (b : Bx) : List (Nat × List Nat) → Nat → F → Option F
  | [], w, f => if w == 65536 then some f else none
  | (_, []) :: _, _, _ => none
  | (n, i :: l) :: r, w, f => match walk b i i l 0 zero with
    | none => none
    | some g => sum b r (w + n) (f.add (g.smul n))

/-- `2 · 0.1004 · 2^40 · 2^16`, rounded up. -/
def target : Int := 14469164882815930

def closed (b : Bx) (l : List (Nat × List Nat)) : Bool :=
  match sum b l 0 zero with
  | none => false
  | some f => 0 < F.lower { f with a0 := Int.sub f.a0 target } b

/-- A certificate: a box is halved across a variable, or closed by weighted lists. -/
inductive Tree where
  | cut (i : Nat) (l r : Tree)
  | shut (l : List (Nat × List Nat))

def half (h : Int) : Option Int := if h % 2 == 0 then some (h / 2) else none

/-- The two halves of a box across variable `i`. -/
def Bx.halve (b : Bx) (i : Nat) : Option (Bx × Bx) :=
  match i with
  | 0 => (half b.h1).map fun h ↦ ({ b with c1 := b.c1 - h, h1 := h }, { b with c1 := b.c1 + h, h1 := h })
  | 1 => (half b.h2).map fun h ↦ ({ b with c2 := b.c2 - h, h2 := h }, { b with c2 := b.c2 + h, h2 := h })
  | 2 => (half b.h3).map fun h ↦ ({ b with c3 := b.c3 - h, h3 := h }, { b with c3 := b.c3 + h, h3 := h })
  | 3 => (half b.h4).map fun h ↦ ({ b with c4 := b.c4 - h, h4 := h }, { b with c4 := b.c4 + h, h4 := h })
  | 4 => (half b.w).map fun h ↦ ({ b with u := b.u - h, w := h }, { b with u := b.u + h, w := h })
  | _ => none

def check : Tree → Bx → Bool
  | .shut l, b => closed b l
  | .cut i l r, b => match b.halve i with
    | none => false
    | some (b₁, b₂) => check l b₁ && check r b₂

end ConvexCover
