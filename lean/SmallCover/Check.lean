module

@[expose] public section

/-!
The check of a part of the tree, in whole numbers, written for the kernel to evaluate (`docs/0008` §7, §9). That it is right is proved in `Sound.lean`.

The three vectors of a step stand in one number, and so do all the vectors of a leaf: a coordinate has 128 bits, and is raised by 2^127.
-/

namespace SmallCover

/-- A turn and a relation. The turn is `q` quarter turns and a turn by `(N² - a², 2 a N) / (N² + a²)`, with `a = a' - 4096` and N = 4096, after a reflection if `f`.
A `q` over 3 counts as 3, and an `r` over 3 as 3. -/
structure Step where
  (f : Bool) (q a' r : Nat)

/-- The tree. The weights, 16 bits each, begin with the last step of the path. The order, 6 bits each, counts the vectors of the steps that have a weight.
`p` and `q` are 2^127 less the coordinates of the point `z`. -/
inductive Tree where
  | leaf (w o p q : Nat)
  | turn (f : Bool) (q a' : Nat) (t0 t1 t2 t3 : Tree)

/-- For a relation and a reflection, the three vectors at the turn `(c, s)` are `c A + s B`, before they are raised. -/
def relV : Nat → Bool → Int × Int
  | 0, false => (Int.negSucc 286458685598750439620197770939300533571269613047729569291837229229692846996985551896188098128248261297247410567503682123946444489688204748799552895028612776161258019911965542590596676529866998509652098159, Int.ofNat 74269742445275019402159724722724072763607301401741438528375233926798583406534996182598244833795737006764124533808348627684283580038697373428461318956142802055248205843550371270064284095028217920368817880)
  | 0, true => (Int.ofNat 286458685598750439620197770939300533570833094734322334037156308094895248106180163101725124245565145532224689567830745245546738535194076874889261824218777785907303888931350021160308447014534985706274603920, Int.negSucc 74269742445275019402159724722724072765290954235067983066128008537180372902686130978362536122549194213296312047138283388921365738534270432686791458031479753284446473474971974594636400144528746087373195559)
  | 1, false => (Int.negSucc 276705363390470159834894694249059531797201814696608067292025973769673193907465514853989253461069102758379799777447207795387899371117851550768449091340565759112451521311936119362586385820325838627479939679, Int.negSucc 104830152031219896062776031685479211655692234469533162334169325273107134901002367623246935744986336700014426099209737608990244917903101085056843271031935300758577072097522524771694485655629857329751228559)
  | 1, true => (Int.ofNat 276705363390470159834894694249059531797817950954150769971541554087369026583106194952010435468630582306091831071732636542925239987287618504788633590009146121657182417006540001823090651076015267005799404960, Int.ofNat 104830152031219896062776031685479211654065906511994532932002080189182228527671006647767178964172782828383082296926351218111843711956659956342421722062692285216803908358259391340226718028521153606139019120)
  | 2, false => (Int.negSucc 265430454415754742425806222446625270849500134388654902482886973297014494171512376357694531189486529039455797760927585058828431025572085404271727657494675049324230003024634421786410405679712010566426479219, Int.ofNat 68817782380679918086690743171533613727612968291152785282801413325492338472724331475501256995987543306457349762461713130756314976247535550599825027796275727270524297836623901698609045437474085980001266290)
  | 2, true => (Int.ofNat 265430454415754742425806222446625270849095659816531868504651413827981084576016265671478112760902726021469045229523280585339640571189663089546171203291407609864990100715571645314868035144052097423481714060, Int.negSucc 68817782380679918086690743171533613729173028289662347270840317308680537933952034657260108230749001444898472123374194600331679513296745651467706879278689867894335866252755524818218779690386952151140406669)
  | _, false => (Int.negSucc 256393099725684908824927574267484183443046436916523071681920248803168598888372064123151365016428887924738900834714717927156574565468822896854189583513577167619478455118177288570776319673036644372322235459, Int.negSucc 97134827076232063369443840799509020934506623857000961805435964939972180163827074597655806130587741503427206100142019483199568729998259327753032026667954665091384698441763589288974084028264749694369369029)
  | _, true => (Int.ofNat 256393099725684908824927574267484183443617344119004124505285809882514393949719200899124150171949411445263003872718238557286831489343590683894005584602904770036721064228571673110768699931573575606242331580, Int.ofNat 97134827076232063369443840799509020932999680655414171789247061470713465425743315912627710234210343099838429645590999129462018962293591282876969177299349842630548800434839349876572759171503151653635781690)
/-- The constants of the relations. -/
def relC : Nat → Nat
  | 0 => 24157251660229020
  | 1 => 21844380155655664
  | 2 => 28727330903470109
  | _ => 30856533717545567
/-- 2^127 in each of six places. -/
def bias : Nat := 776259046150354467574489744231251277630724228867159403178846604815875622005641761323028455678162622246692605855233634680252140821644560815853375746129327144511652628901627809420298616609593247942623597289323034053760788333978451968
/-- 2^127. -/
def B : Nat := 170141183460469231731687303715884105728

def Step.a (s : Step) : Int := Int.subNatNat s.a' 4096
def Step.c (s : Step) : Int := Int.subNatNat 16777216 (Nat.mul (Int.natAbs s.a) (Int.natAbs s.a))
def Step.s (s : Step) : Int := Int.mul (Int.ofNat 8192) s.a
/-- `N² + a²`. -/
def Step.d (s : Step) : Nat := Nat.add 16777216 (Nat.mul (Int.natAbs s.a) (Int.natAbs s.a))

/-- The three vectors of a step, for the weight 1. -/
def Step.pack (s : Step) : Int :=
  match relV s.r s.f with
  | (A, B) => match s.q with
    | 0 => Int.add (Int.mul s.c A) (Int.mul s.s B)
    | 1 => Int.sub (Int.mul s.c B) (Int.mul s.s A)
    | 2 => Int.neg (Int.add (Int.mul s.c A) (Int.mul s.s B))
    | _ => Int.sub (Int.mul s.s A) (Int.mul s.c B)

/-- The steps of weight other than 0, with their weights. -/
def kept : List Step → Nat → List (Nat × Step)
  | [], _ => []
  | s :: l, w => match Nat.mod w 65536 with
    | .zero => kept l (Nat.div w 65536)
    | .succ n => (Nat.succ n, s) :: kept l (Nat.div w 65536)

/-- All the vectors. -/
def table : List (Nat × Step) → Nat
  | [] => 0
  | x :: l => Nat.add (Int.toNat (Int.add (Int.mul (Int.ofNat x.1) x.2.pack) (Int.ofNat bias))) (Nat.mul (table l) (Nat.pow 2 768))

/-- The number `F` of `docs/0008` §7. -/
def force : List (Nat × Step) → Nat
  | [] => 0
  | x :: l => Nat.add (Nat.mul x.1 (Nat.mul x.2.d (relC x.2.r))) (force l)

def len3 : List (Nat × Step) → Nat
  | [] => 0
  | _ :: l => Nat.add (len3 l) 3

/-- The angle of the vector is π or more. -/
def lower (x y : Nat) : Bool := match Nat.ble B y with
  | false => true
  | true => match Nat.beq y B with | false => false | true => Nat.blt x B

/-- `(x, y)` is not before `(a, b)` by angle. The terms of the cross product of the raised coordinates stand on the side where they are positive. -/
def after (a b x y : Nat) : Bool := match lower a b with
  | false => match lower x y with
    | true => true
    | false => Nat.ble (Nat.add (Nat.mul b x) (Nat.mul B (Nat.add a y))) (Nat.add (Nat.mul a y) (Nat.mul B (Nat.add b x)))
  | true => match lower x y with
    | false => false
    | true => Nat.ble (Nat.add (Nat.mul b x) (Nat.mul B (Nat.add a y))) (Nat.add (Nat.mul a y) (Nat.mul B (Nat.add b x)))

/-- `(p, q)`, less 2^127 each, is at most `R` long, with `R2 = R²`. -/
def near (R2 p q : Nat) : Bool :=
  Nat.ble (Nat.add (Nat.add (Nat.mul p p) (Nat.mul q q)) (Nat.mul 2 (Nat.mul B B))) (Nat.add R2 (Nat.mul (Nat.mul 2 B) (Nat.add p q)))

/-- The coordinates of a vector of the table. -/
def getX (T i : Nat) : Nat := Nat.mod (Nat.shiftRight T (Nat.mul 256 i)) 340282366920938463463374607431768211456
def getY (T i : Nat) : Nat := Nat.mod (Nat.shiftRight T (Nat.add (Nat.mul 256 i) 128)) 340282366920938463463374607431768211456
/-- The sum of two raised numbers, raised once. -/
def adv (p x : Nat) : Nat := Nat.sub (Nat.add p x) B

/-- One vector of the order, and then `k`. -/
def walkStep (T R2 : Nat) (k : Nat → Nat → Nat → Nat → Nat → Nat → Bool) (o a b p q seen : Nat) : Bool :=
  Bool.and (Nat.beq (Nat.land 1 (Nat.shiftRight seen (Nat.mod o 64))) 0)
    (Bool.and (after a b (getX T (Nat.mod o 64)) (getY T (Nat.mod o 64)))
      (Bool.and (near R2 (adv p (getX T (Nat.mod o 64))) (adv q (getY T (Nat.mod o 64))))
        (k (Nat.div o 64) (getX T (Nat.mod o 64)) (getY T (Nat.mod o 64)) (adv p (getX T (Nat.mod o 64))) (adv q (getY T (Nat.mod o 64)))
          (Nat.lor seen (Nat.pow 2 (Nat.mod o 64))))))

/-- Follows the order `o` for `m` vectors: from the vector `(a, b)` and the partial sum `(p, q)`, with a bit in `seen` for each vector so far. At the end all have been seen. -/
noncomputable def walk (T R2 full m : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Bool :=
  Nat.rec (fun _ _ _ _ _ seen ↦ Nat.beq seen full) (fun _ k ↦ walkStep T R2 k) m

noncomputable def leafOk (l : List (Nat × Step)) (o p q : Nat) : Bool :=
  let R := Nat.div (Nat.mul (force l) 10000) 10328473600
  match Nat.ble 1 R with
  | false => false
  | true => match Nat.blt R B with
    | false => false
    | true => walk (table l) (Nat.mul R R) (Nat.sub (Nat.pow 2 (len3 l)) 1) (len3 l) o (Nat.add B 1) B p q 0

/-- The check of the tree below a path. The path begins with its last step. -/
noncomputable def check : Tree → List Step → Bool
  | .leaf w o p q, l => leafOk (kept l w) o p q
  | .turn f q a' t0 t1 t2 t3, l => Bool.and (Nat.ble a' 8192) (Bool.and (check t0 (⟨f, q, a', 0⟩ :: l)) (Bool.and (check t1 (⟨f, q, a', 1⟩ :: l))
      (Bool.and (check t2 (⟨f, q, a', 2⟩ :: l)) (check t3 (⟨f, q, a', 3⟩ :: l)))))

/-- The turns of a path are in range. -/
def inRange : List Step → Bool
  | [] => true
  | s :: l => Bool.and (Nat.ble s.a' 8192) (inRange l)

end SmallCover
