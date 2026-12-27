import ChessBound.R5Mask
import ChessBound.R5Total
import ChessBound.R5Ops
/-!
# Program that writes the evaluation of all pairs with a given square of `M`'s king

`r5_square F R` declares `sq_F_R : SqLE F R cs_F_R`. Nothing here is trusted.
-/

namespace Chess.R5.Gen
open Lean Elab Command Meta Chess Chess.R5

def masks : Array Nat := (Array.range 4).map mask
def MN (t : Nat) : Nat := masks[t]!

/-- Data of one file. -/
structure FD where
  kg : Bool
  cs : List Cell
  sp : Bool
  J : Nat
  u : Nat
  s : Nat
deriving Inhabited

def fileD (F R df dr d : Nat) : FD :=
  let (kg, cs) := fileAt F R df dr d
  let sp := cs.any usesX
  let (J, u) := if sp then (R, 5 - R) else (0, 0)
  { kg, cs, sp, J, u, s := Nat.log2 (fileGr kg cs) + 1 }

initialize rwRef : IO.Ref (Array (Array Row)) ← IO.mkRef #[]
def allRows : IO (Array (Array Row)) := do
  let r ← rwRef.get
  if r.size == 8 then return r
  let m ← mach
  let r := (Array.range 8).map fun d => (Array.range m.cnt[d]!).map (rowOf m d)
  rwRef.set r; return r

/-- One step with numbers. -/
def stepN (rows : Array Row) (x : FD) (V : Array Nat) : Array Nat :=
  let g := fun (l : List (Nat × Nat)) => l.foldl (fun s y => s + (if y.1 == 1 then V[y.2]! else y.1 * V[y.2]!)) 0
  let hi := repN 320 * (2 ^ (176 - x.s) - 1)
  let rp := (Array.range 40).map fun r => repN (8 * r) * (2 ^ x.s - 1)
  rows.map fun r =>
    let l := r.N ++ if x.sp then (posX x.J x.u).map fun y => (r.X.getD y.1 []).getD y.2 [] else []
    ((fileN MN x.kg x.cs x.u (l.map g).toArray + rp[r.r]!) >>> x.s) &&& hi

def eT (e : Expr) : Expr := mkApp3 (mkConst ``Eq [1]) natT e e
def eqE (α a b : Expr) : Expr := mkApp3 (mkConst ``Eq [1]) α a b
def rfE (α a : Expr) : Expr := mkApp2 (mkConst ``Eq.refl [1]) α a
def HV : Expr := mkApp (c0 ``Hv) (c0 ``hX)
def HVd : Expr := mkApp (c0 ``Hv_dead) (c0 ``hX)
def fcT : Expr := mkApp2 (mkConst ``Prod [0, 0]) (c0 ``Bool) (lT (c0 ``Cell))
def flE (F R df dr : Nat) : Expr := mkAppN (c0 ``fileAt) #[lit F, lit R, lit df, lit dr]

def cellE : Cell → Expr
  | .fr e o p => mkApp3 (c0 ``Cell.fr) (lit e) (lit o) (boolE p)
  | .rr t e o w p => mkAppN (c0 ``Cell.rr) #[lit t, lit e, lit o, lit w, boolE p]
  | .rs t e o w => mkAppN (c0 ``Cell.rs) #[lit t, lit e, lit o, lit w]
  | .ll t e o w p => mkAppN (c0 ``Cell.ll) #[lit t, lit e, lit o, lit w, boolE p]
  | .ls t e o w => mkAppN (c0 ``Cell.ls) #[lit t, lit e, lit o, lit w]
  | .dk => c0 ``Cell.dk
  | .dr t => mkApp (c0 ``Cell.dr) (lit t)
  | .dl t => mkApp (c0 ``Cell.dl) (lit t)
  | .mk => c0 ``Cell.mk

/-- A step of the evaluation: the function of the file with its proof, and the arguments of `StepT` for it. -/
structure Stp where
  St : Expr
  ok : Expr
  F : Expr
  hF : Expr
  x : FD
  cs : Expr
  d : Nat

/-- Declares the function of file `d` for these kings. -/
def addFn (name : String) (F R df dr d : Nat) : CommandElabM Stp := do
  let x := fileD F R df dr d
  let a := arity x.sp x.J x.u
  let fT := (List.range a).foldl (fun e _ => Expr.forallE `s natT e .default) natT
  addE (nm name) fT (fileE (fun t => lit (MN t)) x.kg x.sp x.cs x.J x.u)
  let csE := listE (c0 ``Cell) (x.cs.map cellE)
  let args := #[nmE "MM", boolE x.sp, boolE x.kg, csE, lit x.J, lit x.u]
  -- the same with variables for the operations
  let ops := #[``Nat.add, ``Nat.mul, ``Nat.shiftRight, ``Nat.shiftLeft, ``Nat.land]
  let vs := #[`ad, `ml, `sr, `sl, `ld].map fun n => Expr.fvar ⟨n⟩
  let bin := Expr.forallE `a natT (.forallE `b natT natT .default) .default
  let body := (nm name, (fileE (fun t => lit (MN t)) x.kg x.sp x.cs x.J x.u))
  let bodyV := body.2.replace fun e => match e with
    | .const n _ => (ops.idxOf? n).map fun i => vs[i]!
    | _ => none
  let ap := mkAppN bodyV ((Array.range a).map fun j => .bvar (a - 1 - j))
  let pfV := (List.range a).foldl (fun e _ => Expr.lam `s natT e .default) (rfE natT ap.headBeta)
  let tyV := mkAppN (c0 ``AllEq) #[lit a, bodyV, mkAppN (c0 ``genLG) (vs ++ args)]
  let close := fun (all : Bool) (e : Expr) => (e.abstract vs) |> fun e =>
    #[`ad, `ml, `sr, `sl, `ld].foldr (fun n e => if all then Expr.forallE n bin e .default else .lam n bin e .default) e
  addT (nm (name ++ "_eqV")) (close true tyV) (close false pfV)
  let ty := mkAppN (c0 ``AllEq) #[lit a, nmE name, mkAppN (c0 ``genL) args]
  let pf := mkAppN (c0 ``AllEq.ofG) (#[lit a, nmE name] ++ args ++ #[mkAppN (nmE (name ++ "_eqV")) (ops.map c0)])
  addT (nm (name ++ "_eq")) ty pf
  let S := if x.sp then s!"St{d}_{x.J}" else s!"St{d}"
  return { St := nmE S, ok := nmE (S ++ "_ok"), F := nmE name, hF := nmE (name ++ "_eq"), x, cs := csE, d }

/-- `e * 2 ^ s` -/
def mulP (e : Expr) (s : Nat) : Expr :=
  mkApp6 (mkConst ``HMul.hMul [0, 0, 0]) natT natT natT (mkApp2 (mkConst ``instHMul [0]) natT (c0 ``instMulNat)) e
    (mkApp6 (mkConst ``HPow.hPow [0, 0, 0]) natT natT natT
      (mkApp3 (mkConst ``instHPow [0, 0]) natT natT (mkApp2 (mkConst ``instPowNat [0]) natT (c0 ``instNatPowNat)))
      (mkApp3 (mkConst ``OfNat.ofNat [0]) natT (lit 2) (mkApp (c0 ``instOfNatNat) (lit 2))) (lit s))

/-- Vector and proof after a step. `k` files are done, `V` and `h` belong to them, `e` is the factor. -/
def stepE (fl : Expr) (st : Stp) (k : Nat) (V h e : Expr) : Expr × Expr × Expr :=
  let x := st.x
  let V' := mkApp3 st.St st.F (lit x.s) V
  let h' := mkAppN st.ok #[lit k, HV, fl, V, e, nmE "MM", boolE x.kg, st.cs, st.F, lit x.s,
    rfE natT (lit st.d), HVd, h, nmE "MM_ok", rfE fcT (mkApp4 (mkConst ``Prod.mk [0, 0]) (c0 ``Bool) (lT (c0 ``Cell)) (boolE x.kg) st.cs),
    st.hF, rflB]
  (V', h', mulP e x.s)

def vecT (n d : Nat) (V fl : Expr) (k : Nat) (e : Expr) : Expr :=
  mkAppN (c0 ``VecOK) #[lit n, nmE s!"Tb{d}", nmE s!"Rr{d}", V, mkApp3 (c0 ``VF) HV fl (lit k), e]

/-- Sum of the first eight digits. -/
def dsN (x : Nat) : Nat := (List.range 8).foldl (fun s i => s + (x >>> (176 * i)) % 2 ^ 176) 0

/-- A step whose vector is stored: declares the vector `nam`, the equality (checked in portions) and `nam_ok`. `Vx`, `hx`
belong to the vector before, with the factor `ex`; `V`, `e` are the new numbers. -/
partial def addVec (nam : String) (d : Nat) (st : Stp) (fl : Expr) (k : Nat) (Vx hx ex : Expr) (V : Array Nat) (e : Nat) :
    CommandElabM Unit := do
  let m ← mach
  let (V', h', e') := stepE fl st k Vx hx ex
  let n := depth m.cnt[d]!
  addE (nm nam) (pT natT n) (treeE natT (fun i => lit V[i]!) (lit V[0]!) m.cnt[d]! n 0 1)
  -- comparison in portions
  let rec go (j o : Nat) (x y : Expr) : CommandElabM Expr := do
    if n - j < 2 || j ≥ 3 then
      let t := s!"{nam}_c{j}_{o}"
      let k := n - j
      addT (nm t) (isTrue (mkApp3 (c0 ``eqP) (lit k) x y)) rflB
      return mkApp4 (c0 ``eqP_eq) (lit k) x y (nmE t)
    else
      let h1 ← go (j + 1) o (.proj ``Prod 0 x) (.proj ``Prod 0 y)
      let h2 ← go (j + 1) (o + 2 ^ j) (.proj ``Prod 1 x) (.proj ``Prod 1 y)
      return mkAppN (c0 ``eqP_join) #[lit (n - j - 1), x, y, h1, h2]
  let pf ← go 0 0 V' (nmE nam)
  addT (nm (nam ++ "_eq")) (eqE (pT natT n) V' (nmE nam)) pf
  addT (nm (nam ++ "_ok")) (vecT n d (nmE nam) fl (k + 1) (lit e))
    (mkAppN (c0 ``VecOK.eq) #[lit n, nmE s!"Tb{d}", nmE s!"Rr{d}", V', nmE nam, mkApp3 (c0 ``VF) HV fl (lit (k + 1)),
      e', lit e, h', nmE (nam ++ "_eq"), rflB])

/-- Files `7, ..., lo` without `D`'s king; the vectors are stored. Returns vectors and factors, index = file. -/
def addM (F R lo : Nat) : CommandElabM (Array (Array Nat × Nat)) := do
  let m ← mach
  let rows ← allRows
  let t0 ← IO.monoMsNow
  let fl := flE F R 100 0
  let mut V := m.top
  let mut e := 1
  let mut out : Array (Array Nat × Nat) := Array.replicate 9 (#[], 0)
  out := out.set! 8 (V, 1)
  for k in List.range (8 - lo) do
    let d := 7 - k
    let st ← addFn s!"Fm{F}{R}_{d}" F R 100 0 d
    let (Vn, hn) := if k == 0 then (nmE "V8", nmE "V8_ok") else (nmE s!"Vm{F}{R}_{d+1}", nmE s!"Vm{F}{R}_{d+1}_ok")
    let e0 := e
    V := stepN rows[d]! st.x V; e := e * 2 ^ st.x.s
    addVec s!"Vm{F}{R}_{d}" d st fl k Vn hn (lit e0) V e
    out := out.set! d (V, e)
    logT s!"square {F}{R}, file {d}, checked" t0
  return out

/-- One pair; returns the bound. Tests: `bad = 1` lowers the value by 1, `bad = 2` lowers the bound by 1; the kernel must refuse. -/
def addPair (F R df dr : Nat) (Vs : Array (Array Nat × Nat)) (bad : Nat := 0) (val : Option Nat := none) : CommandElabM Nat := do
  let m ← mach
  let rows ← allRows
  let t0 ← IO.monoMsNow
  let fl := flE F R df dr
  let b := df + 3
  let (V0, e0) := Vs[b]!
  let mut V := V0
  let mut ev := e0
  let mut Vx := nmE s!"Vm{F}{R}_{b}"
  let mut ex := lit e0
  let nb := depth m.cnt[b]!
  let mut h := mkAppN (c0 ``VecOK.congr) #[lit nb, nmE s!"Tb{b}", nmE s!"Rr{b}", Vx, HV, flE F R 100 0, fl, lit (8 - b), ex,
    nmE s!"Vm{F}{R}_{b}_ok", rflB]
  -- the largest pairs are split: the vector before file 5 is stored
  let j0 := if b == 6 then 1 else 0
  if b == 6 then
    let nam := s!"Vd{F}{R}_{df}{dr}{if bad == 0 then "" else s!"b{bad}"}"
    let st ← addFn (nam ++ "_f") F R df dr 5
    V := stepN rows[5]! st.x V
    ev := ev * 2 ^ st.x.s
    addVec nam 5 st fl 2 Vx h ex V ev
    Vx := nmE nam; h := nmE (nam ++ "_ok"); ex := lit ev
  for j in (List.range b).drop j0 do
    let d := b - 1 - j
    let st ← addFn s!"Fd{F}{R}_{df}{dr}{if bad == 0 then "" else s!"b{bad}"}_{d}" F R df dr d
    let (V', h', e') := stepE fl st (8 - b + j) Vx h ex
    if val.isNone then V := stepN rows[d]! st.x V
    ev := ev * 2 ^ st.x.s
    Vx := V'; h := h'; ex := e'
  let v := val.getD (dsN V[0]!) - (if bad == 1 then 1 else 0)
  let c := (ev * v + 2 ^ 24 * Ew F R df dr - 1) / (2 ^ 24 * Ew F R df dr) - (if bad == 2 then 1 else 0)
  logT s!"pair {F}{R} {df}{dr}, numbers, value {v}, bound {c}" t0
  let nam := s!"pr{F}{R}_{df}{dr}{if bad == 0 then "" else s!"b{bad}"}"
  addT (nm (nam ++ "_v")) (isTrue (mkApp2 (c0 ``Nat.beq) (mkApp (c0 ``dsum) Vx) (lit v))) rflB
  logT s!"pair {F}{R} {df}{dr}, value checked" t0
  addT (nm nam) (mkAppN (c0 ``PairLE) #[lit F, lit R, lit df, lit dr, lit c])
    (mkAppN (c0 ``PairLE.of) #[nmE "Tb0", nmE "Rr0", Vx, lit F, lit R, lit df, lit dr, ex, lit v, lit c, h, rflB,
      nmE (nam ++ "_v"), rflB])
  logT s!"pair {F}{R} {df}{dr}, checked" t0
  return c

/-- `vals`: the values of the 32 pairs (0 for kings beside each other), computed by a program outside of Lean. -/
def addSquare (F R : Nat) (vals : Array Nat) : CommandElabM Unit := do
  let Vs ← addM F R 3
  let mut cs : Array Nat := #[]
  for df in List.range 4 do
    for dr in List.range 8 do
      if adjK F R df dr then cs := cs.push 0
      else cs := cs.push (← addPair F R df dr Vs 0 vals[8 * df + dr]?)
  let csE := listE natT (cs.map lit).toList
  addE (nm s!"cs{F}{R}") (lT natT) csE
  let adj := fun (df dr : Nat) => isTrue (mkApp4 (c0 ``adjK) (lit F) (lit R) (lit df) (lit dr))
  let prs := (Array.range 32).map fun i =>
    let df := i / 8; let dr := i % 8
    let p := mkAppN (c0 ``PairLE) #[lit F, lit R, lit df, lit dr, lit cs[i]!]
    if adjK F R df dr then mkApp3 (c0 ``Or.inl) (adj df dr) p rflB
    else mkApp3 (c0 ``Or.inr) (adj df dr) p (nmE s!"pr{F}{R}_{df}{dr}")
  addT (nm s!"sq{F}{R}") (mkApp3 (c0 ``SqLE) (lit F) (lit R) (nmE s!"cs{F}{R}"))
    (mkAppN (c0 ``SqLE.of) (#[lit F, lit R, nmE s!"cs{F}{R}"] ++ prs))

elab "r5_square " f:num r:num v:num* : command => addSquare f.getNat r.getNat (v.map (·.getNat))
/-- Test: files 7 to 3 and one pair. -/
elab "r5_pair " f:num r:num df:num dr:num bad:num : command => do
  let Vs ← addM f.getNat r.getNat (df.getNat + 3)
  discard <| addPair f.getNat r.getNat df.getNat dr.getNat Vs bad.getNat

end Chess.R5.Gen
