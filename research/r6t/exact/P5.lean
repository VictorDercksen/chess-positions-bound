import K26
import ChessBound.R6IfaceE
namespace Chess.R5.T.Ex
open Lean Elab Command
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
set_option Elab.async false

noncomputable def wn (js : List (Fl × Bool)) : Nat := List.rec 1 (fun x _ ih => Nat.mul (Fl.rec (motive := fun _ => Nat) 8 6 6 7 x.1) ih) js
noncomputable def wd8 (js : List (Fl × Bool)) : Nat := List.rec 1 (fun _ _ ih => Nat.mul 8 ih) js
noncomputable def cmpX (sb tp x L : Nat) : Bool := Nat.beq (Nat.land (Nat.add x (Nat.sub sb L)) tp) 0

def flE : Fl → Expr | .o => mkConst ``Fl.o | .g => mkConst ``Fl.g | .h => mkConst ``Fl.h | .n => mkConst ``Fl.n
def bE (b : Bool) : Expr := mkConst (if b then ``true else ``false)
def pT : Expr := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``Fl) (mkConst ``Bool)
def lT : Expr := mkApp (mkConst ``List [0]) pT
def jN (a b g h c : Nat) : Name := .str `Chess.R5.T.Ex s!"J{a}{b}{g}{h}{c}"
elab "mkJ" : command => do
  for c in [0:2] do for a in [0:5] do for b in [0:5-a] do for g in [0:5] do for h in [0:9] do
    let mk := fun (f : Fl) (c0 : Bool) (n : Name) => mkApp3 (mkConst ``List.cons [0]) pT (mkApp4 (mkConst ``Prod.mk [0,0]) (mkConst ``Fl) (mkConst ``Bool) (flE f) (bE c0)) (mkConst n)
    let e := if h > 0 then mk .h (c == 1) (jN a b g (h-1) c) else if g > 0 then mk .g (c == 0) (jN a b (g-1) 0 c)
      else if b > 0 then mk .o false (jN a (b-1) 0 0 c) else if a > 0 then mk .o true (jN (a-1) 0 0 0 c) else mkApp (mkConst ``List.nil [0]) pT
    constN (jN a b g h c) e lT
  constN `Chess.R5.T.Ex.tpX (mkRawNatLit (joinB (Array.replicate 4050 (2^79)) 80)) (mkConst ``Nat)
  constN `Chess.R5.T.Ex.sbX (mkRawNatLit (joinB (Array.replicate 4050 (2^79-1)) 80)) (mkConst ``Nat)
  constN `Chess.R5.T.Ex.LVt (mkRawNatLit (joinB (Array.replicate 4050 (2^25)) 80)) (mkConst ``Nat)
mkJ
noncomputable def ck (k : Kt) (m : Mc) (c : Nat) (js : List (Fl × Bool)) (LV : Nat) : Bool :=
  cmpX sbX tpX (RR js k m) (Nat.mul (Nat.div (Nat.mul c (wn js)) (Nat.mul (wd8 js) (2 ^ 26))) LV)

/-- all classes g, h for given o0, o1, c -/
def okI (td : Nat) (i : Iv) : Bool := i.o0 + i.o1 ≤ R6.lim6 td .o && i.g ≤ R6.lim6 td .g && i.h ≤ R6.lim6 td .h
def lvD (n q : Nat) (i : Iv) : Nat := Id.run do
  let mut m := 2 ^ 60
  for td in [0:3] do if okI td i then for g in [q:3] do
    let p := i.o0 + i.o1 + i.g
    m := min m ((((R6.fXE.getD g []).getD td []).getD n 0) * (R6.wD td .o) ^ p * (R6.wD td .h) ^ i.h * 2 ^ 26 / (2 ^ 20 * 1000 ^ (p + i.h)))
  return m
elab "mkLV " n:num : command => do
  for q in [0:3] do
    let v := joinB (Isa.map (lvD n.getNat q)) 80
    constN (.str `Chess.R5.T.Ex s!"LV{n.getNat}_{q}") (mkRawNatLit (joinB (Array.replicate 27 v) 12000)) (mkConst ``Nat)
mkLV 26
def grpJ (o g h : Nat) : Nat := if o ≤ 2 && g ≤ 1 && h ≤ 2 then 0 else if o ≤ 3 && g ≤ 2 && h ≤ 4 then 1 else 2
elab "tstJ " nm:ident a:num b:num c:num k:ident n:num cc:num : command => do
  let mut l := mkApp (mkConst ``List.nil [0]) (mkConst ``Bool)
  let mut e := mkConst ``true
  for g in [0:5] do for h in [0:9] do
    let s := a.getNat + b.getNat + g + h
    if s ≤ n.getNat then
      e := mkApp2 (mkConst ``and) (mkApp5 (mkConst ``ck) (mkConst (`Chess.R5.T.Ex ++ k.getId)) (mkConst (.str `Chess.R5.T.Ex s!"mk{n.getNat - s}")) (mkRawNatLit cc.getNat) (mkConst (jN a.getNat b.getNat g h c.getNat)) (mkConst (.str `Chess.R5.T.Ex s!"LV{n.getNat}_{grpJ (a.getNat+b.getNat) g h}"))) e
  let t := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) e (mkConst ``true)
  let pf := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``true)
  let t0 ← IO.monoMsNow
  liftCoreM do addDecl (.thmDecl { name := nm.getId, levelParams := [], type := t, value := pf })
  logInfo m!"{(← IO.monoMsNow) - t0} ms"
run_cmd logInfo m!"{tups 26}"
tstJ a0 0 0 0 k26_0_0_0_0_0_8_8_12 26 54995491652620848726016
tstJ a1 0 0 1 k26_0_0_0_0_0_8_8_12 26 54995491652620848726016
tstJ a2 0 1 0 k26_0_0_0_0_0_8_8_12 26 54995491652620848726016
tstJ a3 0 1 1 k26_0_0_0_0_0_8_8_12 26 54995491652620848726016
tstJ a4 0 2 0 k26_0_0_0_0_0_8_8_12 26 54995491652620848726016
tstJ a5 0 2 1 k26_0_0_0_0_0_8_8_12 26 54995491652620848726016
tstJ a6 0 3 0 k26_0_0_0_0_0_8_8_12 26 54995491652620848726016
tstJ a7 0 3 1 k26_0_0_0_0_0_8_8_12 26 54995491652620848726016
tstJ a8 0 4 0 k26_0_0_0_0_0_8_8_12 26 54995491652620848726016
tstJ a9 0 4 1 k26_0_0_0_0_0_8_8_12 26 54995491652620848726016
tstJ a10 1 0 0 k26_0_0_0_0_0_8_8_12 26 54995491652620848726016
tstJ a11 1 0 1 k26_0_0_0_0_0_8_8_12 26 54995491652620848726016
tstJ a12 1 1 0 k26_0_0_0_0_0_8_8_12 26 54995491652620848726016
tstJ a13 1 1 1 k26_0_0_0_0_0_8_8_12 26 54995491652620848726016
tstJ a14 1 2 0 k26_0_0_0_0_0_8_8_12 26 54995491652620848726016
tstJ a15 1 2 1 k26_0_0_0_0_0_8_8_12 26 54995491652620848726016
tstJ a16 1 3 0 k26_0_0_0_0_0_8_8_12 26 54995491652620848726016
tstJ a17 1 3 1 k26_0_0_0_0_0_8_8_12 26 54995491652620848726016
tstJ a18 2 0 0 k26_0_0_0_0_0_8_8_12 26 54995491652620848726016
tstJ a19 2 0 1 k26_0_0_0_0_0_8_8_12 26 54995491652620848726016
tstJ a20 2 1 0 k26_0_0_0_0_0_8_8_12 26 54995491652620848726016
tstJ a21 2 1 1 k26_0_0_0_0_0_8_8_12 26 54995491652620848726016
tstJ a22 2 2 0 k26_0_0_0_0_0_8_8_12 26 54995491652620848726016
tstJ a23 2 2 1 k26_0_0_0_0_0_8_8_12 26 54995491652620848726016
tstJ a24 3 0 0 k26_0_0_0_0_0_8_8_12 26 54995491652620848726016
tstJ a25 3 0 1 k26_0_0_0_0_0_8_8_12 26 54995491652620848726016
tstJ a26 3 1 0 k26_0_0_0_0_0_8_8_12 26 54995491652620848726016
tstJ a27 3 1 1 k26_0_0_0_0_0_8_8_12 26 54995491652620848726016
tstJ a28 4 0 0 k26_0_0_0_0_0_8_8_12 26 54995491652620848726016
tstJ a29 4 0 1 k26_0_0_0_0_0_8_8_12 26 54995491652620848726016
tstJ a30 0 0 0 k26_0_0_0_0_0_8_8_12 26 54995216675162585621772
tstJ a31 0 0 1 k26_0_0_0_0_0_8_8_12 26 54995216675162585621772
tstJ a32 0 1 0 k26_0_0_0_0_0_8_8_12 26 54995216675162585621772
tstJ a33 0 1 1 k26_0_0_0_0_0_8_8_12 26 54995216675162585621772
tstJ a34 0 2 0 k26_0_0_0_0_0_8_8_12 26 54995216675162585621772
tstJ a35 0 2 1 k26_0_0_0_0_0_8_8_12 26 54995216675162585621772
tstJ a36 0 3 0 k26_0_0_0_0_0_8_8_12 26 54995216675162585621772
tstJ a37 0 3 1 k26_0_0_0_0_0_8_8_12 26 54995216675162585621772
tstJ a38 0 4 0 k26_0_0_0_0_0_8_8_12 26 54995216675162585621772
tstJ a39 0 4 1 k26_0_0_0_0_0_8_8_12 26 54995216675162585621772
tstJ a40 1 0 0 k26_0_0_0_0_0_8_8_12 26 54995216675162585621772
tstJ a41 1 0 1 k26_0_0_0_0_0_8_8_12 26 54995216675162585621772
tstJ a42 1 1 0 k26_0_0_0_0_0_8_8_12 26 54995216675162585621772
tstJ a43 1 1 1 k26_0_0_0_0_0_8_8_12 26 54995216675162585621772
tstJ a44 1 2 0 k26_0_0_0_0_0_8_8_12 26 54995216675162585621772
tstJ a45 1 2 1 k26_0_0_0_0_0_8_8_12 26 54995216675162585621772
tstJ a46 1 3 0 k26_0_0_0_0_0_8_8_12 26 54995216675162585621772
tstJ a47 1 3 1 k26_0_0_0_0_0_8_8_12 26 54995216675162585621772
tstJ a48 2 0 0 k26_0_0_0_0_0_8_8_12 26 54995216675162585621772
tstJ a49 2 0 1 k26_0_0_0_0_0_8_8_12 26 54995216675162585621772
tstJ a50 2 1 0 k26_0_0_0_0_0_8_8_12 26 54995216675162585621772
tstJ a51 2 1 1 k26_0_0_0_0_0_8_8_12 26 54995216675162585621772
tstJ a52 2 2 0 k26_0_0_0_0_0_8_8_12 26 54995216675162585621772
tstJ a53 2 2 1 k26_0_0_0_0_0_8_8_12 26 54995216675162585621772
tstJ a54 3 0 0 k26_0_0_0_0_0_8_8_12 26 54995216675162585621772
tstJ a55 3 0 1 k26_0_0_0_0_0_8_8_12 26 54995216675162585621772
tstJ a56 3 1 0 k26_0_0_0_0_0_8_8_12 26 54995216675162585621772
tstJ a57 3 1 1 k26_0_0_0_0_0_8_8_12 26 54995216675162585621772
tstJ a58 4 0 0 k26_0_0_0_0_0_8_8_12 26 54995216675162585621772
tstJ a59 4 0 1 k26_0_0_0_0_0_8_8_12 26 54995216675162585621772
end Chess.R5.T.Ex
