import ChessBound.R7Native
import ChessBound.R7Store
import ChessBound.R7Pair
import ChessBound.R7Pairs
import ChessBound.R7Cfg
import ChessBound.R6Gen
/-!
# Programs that write the evaluation with states of the lines of `D`'s king

Two machines (`E`: `D`'s king of type 0, 1, 2, `I`: types 3, 4, 5), read from `research/r6/mach_E.txt`, `mach_I.txt`. Nothing here is trusted: every
declaration is checked by the kernel. The programs do not build the exact pawn machine.
-/

namespace Chess.R7.Gen
open Lean Elab Command Meta Chess Chess.R5 Chess.R6 Chess.R7 Chess.R5.Gen Chess.R6.Gen

deriving instance Inhabited for Km
deriving instance Inhabited for Tm
deriving instance Inhabited for Cl
deriving instance Inhabited for Fr

structure M7 where
  (sb ua f1 : Nat)
  sig : Array Nat
  top : Array (Array Nat)
  fn : Array (Array (Array Lt2))

initialize m7Ref : IO.Ref (Std.HashMap String M7) ← IO.mkRef {}
def m7 (X : String) : IO M7 := do
  if let some m := (← m7Ref.get)[X]? then return m
  let ls := (← IO.FS.lines s!"research/r6/mach_{X}.txt").map nums
  let h := ls[0]!; let sig := ls[1]!
  let nt := ls[2]![0]!
  let top := ls.extract 3 (3 + nt)
  let mut p := 3 + nt
  let mut fn : Array (Array (Array Lt2)) := Array.replicate 8 #[]
  for d in [7, 6, 5, 4, 3, 2] do
    let c := ls[p]![0]!; p := p + 1
    fn := fn.set! d ((Array.range c).map fun i => (ls.extract (p + 10 * i) (p + 10 * i + 10)).map prs)
    p := p + 10 * c
  let c := ls[p]![0]!; p := p + 1 + c
  let f1 := ls[p]![1]!
  for d in [1, 0] do
    let c := ls[p]![0]!; p := p + 1
    fn := fn.set! d ((Array.range c).map fun i => (ls.extract (p + 10 * i) (p + 10 * i + 10)).map prs)
    p := p + 10 * c
  let r : M7 := { sb := h[0]!, ua := h[3]!, f1, sig, top, fn }
  m7Ref.modify (·.insert X r); return r

def cnt7 (m : M7) (d : Nat) : Nat := if d == 8 then m.top.size else m.fn[d]!.size

/-! ## A file, for numbers and for expressions -/

structure Ops (α : Type) where
  (ad ml sr sl ld : α → α → α)
  num : Nat → α

def opsN : Ops Nat := ⟨(· + ·), (· * ·), (· >>> ·), (· <<< ·), (· &&& ·), id⟩
def opsE (o : Array Expr) : Ops Expr :=
  let f := fun i a b => mkApp2 o[i]! a b
  ⟨f 0, f 1, f 2, f 3, f 4, lit⟩
def opsC : Array Expr := #[``Nat.add, ``Nat.mul, ``Nat.shiftRight, ``Nat.shiftLeft, ``Nat.land].map c0

initialize mskRef : IO.Ref (Array Nat) ← IO.mkRef ((Array.range 4).map mask)

/-- State `j` of a file; `A τ j'` are the arguments. Same operations as `uETG`. -/
def runF {α : Type} [Inhabited α] (o : Ops α) (mk : Array Nat) (f : Fr) (A : Nat → Nat → α) (js : List Nat) : List α := Id.run do
  let cs := f.cs.toArray
  let n := cs.size
  let M := fun (t : Nat) => o.num mk[t]!
  let h := fun (t : Nat) => 200 * 2 ^ t
  let me := fun (e : Nat) (y : α) => if e == 1 then y else o.ml (o.num e) y
  let lP := fun t y => o.ad (o.ld y (M t)) (o.ld (o.sr y (o.num (h t))) (M t))
  let anyS := f.cs.any Cl.sp
  let inn := fun (x : α) => if f.kg then o.ml (o.ld (o.sr x (o.num 1400)) (M 3)) (o.num (1 + 2 ^ 200)) else x
  -- key: cell, pawns after the white one, pawns before it + 1 (0: none), inner state
  let rec go (r p k j : Nat) (fuel : Nat) (me' : Std.HashMap (Nat × Nat × Nat × Nat) α) : α × Std.HashMap (Nat × Nat × Nat × Nat) α :=
    match fuel with
    | 0 => (o.num 0, me')
    | fuel + 1 =>
    match me'[(r, p, k, j)]? with
    | some v => (v, me')
    | none => Id.run do
      let mut T := me'
      let mut v : α := o.num 0
      if r == n then
        let τ : Option Nat := if k == 0 then (if p < 7 then some p else none) else if anyS && k - 1 + p ≤ 5 then some (xt (k - 1) p) else none
        v := match τ, f.out.getD j none with | some τ, some j' => A τ j' | _, _ => o.num 0
        v := inn v
      else
        let c := cs[r]!
        let mut first := true
        for tm in c.tm j do
          let (q, k') := match tm with
            | .pn .. => (p + 1, k) | .wp .. => (0, p + 1) | _ => (p, k)
          let (a, T') := go (r + 1) q k' tm.j fuel T
          T := T'
          let y := match tm with
            | .em e _ => me e a
            | .of x w _ => match c.p with
              | .fr => if x == 8 then o.sr a (o.num 1597) else o.sr (o.ml a (o.num x)) (o.num 1600)
              | .rr t => o.sr (o.ml (o.ld a (M t)) (o.num (x + w * 2 ^ (h t)))) (o.num 1600)
              | .ll t => o.ld (o.sr (o.ml a (o.num (w + x * 2 ^ (h t)))) (o.num (h t + 1600))) (M t)
            | .kd _ => match c.p with
              | .fr => a | .rr t => o.ml (o.ld a (M t)) (o.num (1 + 2 ^ (h t))) | .ll t => lP t a
            | .km _ => o.sl (o.ld (o.sr a (o.num 200)) (M 3)) (o.num 200)
            | .pn e _ | .wp e _ => match c.p with
              | .fr => me e a | .rr t => o.ml (o.ld a (M t)) (o.num (e * (1 + 2 ^ (h t)))) | .ll t => o.ld (o.sr (o.ml a (o.num (e * (1 + 2 ^ (h t))))) (o.num (h t))) (M t)
          v := if first then y else o.ad v y
          first := false
      return (v, T.insert (r, p, k, j) v)
  let mut T : Std.HashMap (Nat × Nat × Nat × Nat) α := {}
  let mut out : List α := []
  for j in js do
    let mut v : α := o.num 0
    let mut first := true
    for s in f.inn.getD j [] do
      let (a, T') := go 0 0 0 s (n + 2) T
      T := T'
      let y := if f.kg then o.sl (o.ad (o.ld a (M 3)) (o.ld (o.sr a (o.num 200)) (M 3))) (o.num 1400) else a
      v := if first then y else o.ad v y
      first := false
    out := v :: out
  return out.reverse

def rp (s : Nat) : Nat := repN 224 * (2 ^ s - 1)
def rh (s : Nat) : Nat := repN 320 * (2 ^ (200 - s) - 1)
def rnd1 {α : Type} (o : Ops α) (s : Nat) (x : α) : α := o.ld (o.sr (o.ad x (o.num (rp s))) (o.num s)) (o.num (rh s))

/-- One step with numbers: `V[t][j]`. -/
def stepN7 (m : M7) (d : Nat) (f : Fr) (L L' : List Nat) (s : Nat) (V : Array (Array Nat)) : IO (Array (Array Nat)) := do
  let mk ← mskRef.get
  let rb := rp m.sb; let hb := rh m.sb; let ps := rp s; let hs := rh s
  return m.fn[d]!.map fun fn =>
    let A := (Array.range 8).map fun j => if L'.contains j then
        fn.map fun l => ((l.foldl (fun s y => s + y.1 * V[y.2]![j]!) 0 + rb) >>> m.sb) &&& hb
      else #[]
    let r := runF opsN mk f (fun τ j => A[j]![τ]!) L
    (L.zip r).foldl (fun a x => a.set! x.1 (((x.2 + ps) >>> s) &&& hs)) (Array.replicate 8 0)

/-! ## Stored entries, see `R7Store` -/

def packLeaves (v : Array Nat) (keep : Nat := Nv.keepB) : Array Expr × Array Nat :=
  let (C, l, new) := Nv.pack v keep
  let e := C.map lit
  let z := lit 0
  (l.map fun bs => bs.foldl (fun r (c, k) => mkApp3 (c0 ``st) r (if c == 0 then z else e[c - 1]!) (lit k)) z, new)

/-- A file in the form of `R7Native`. -/
def nvF (f : Fr) : Nv.Fi :=
  let tm := fun (t : Tm) => match t with
    | .em e j => (⟨0, e, 0, j⟩ : Nv.Te) | .of o w j => ⟨1, o, w, j⟩ | .pn e j => ⟨2, e, 0, j⟩ | .wp e j => ⟨3, e, 0, j⟩
    | .kd j => ⟨4, 0, 0, j⟩ | .km j => ⟨5, 0, 0, j⟩
  { kg := f.kg, sp := f.cs.any Cl.sp, inn := f.inn.toArray, out := f.out.toArray
    cs := f.cs.toArray.map fun c =>
      let (p, t) := match c.p with | .fr => (0, 0) | .rr t => (1, t) | .ll t => (2, t)
      ⟨p, t, c.t.toArray.map fun l => l.map tm⟩ }

/-! ## Expressions -/

def p3T : Expr := pT natT 3
def p4T : Expr := pT natT 4
def mk8E (α : Expr) (a : Array Expr) : Expr := treeE α (fun i => a[i]!) a[0]! 8 3 0 1
def tmE : Tm → Expr
  | .em e j => mkApp2 (c0 ``Tm.em) (lit e) (lit j)
  | .of o w j => mkApp3 (c0 ``Tm.of) (lit o) (lit w) (lit j)
  | .pn e j => mkApp2 (c0 ``Tm.pn) (lit e) (lit j)
  | .wp e j => mkApp2 (c0 ``Tm.wp) (lit e) (lit j)
  | .kd j => mkApp (c0 ``Tm.kd) (lit j)
  | .km j => mkApp (c0 ``Tm.km) (lit j)
def kmE : Km → Expr
  | .fr => c0 ``Km.fr | .rr t => mkApp (c0 ``Km.rr) (lit t) | .ll t => mkApp (c0 ``Km.ll) (lit t)
def optE : Option Nat → Expr
  | none => mkApp (mkConst ``Option.none [0]) natT
  | some j => mkApp2 (mkConst ``Option.some [0]) natT (lit j)
def optT : Expr := mkApp (mkConst ``Option [0]) natT
def frE (f : Fr) : Expr :=
  mkApp5 (c0 ``Fr.mk) (boolE f.kg)
    (listE (c0 ``Cl) (f.cs.map fun c => mkApp2 (c0 ``Cl.mk) (kmE c.p) (listE (lT (c0 ``Tm)) (c.t.map fun l => listE (c0 ``Tm) (l.map tmE)))))
    (listE (lT natT) (f.inn.map lnE)) (listE optT (f.out.map optE)) (listE lt2T (f.mx.map lpE))

def idσ : Expr := .lam `j natT (.bvar 0) .default

/-- Declares the function `nam` of a file with the proof `nam_ok : GOK f s 3 3 σ L nam`; `f` is an expression for the file, `L` the states. -/
def addG (nam : String) (f : Fr) (fE : Expr) (s : Nat) (σ : Nat → Nat) (σE : Expr) (Lo : List (Option Nat)) : CommandElabM Unit := do
  let mk ← mskRef.get
  let argT := pT p4T 3
  let vs := #[`ad, `ml, `sr, `sl, `ld].map fun n => Expr.fvar ⟨n⟩
  let x := Expr.fvar ⟨`x⟩
  let sl := (Array.range 8).map fun j => pth 3 j x
  let ty := (Array.range 8).map fun j => (Array.range 10).map fun τ => pth 4 τ sl[j]!
  let js := Lo.filterMap id
  let body := fun (o : Array Expr) =>
    let r := runF (opsE o) mk f (fun τ j => ty[σ j]![τ]!) js
    let v := (js.zip r).map fun y => (y.1, rnd1 (opsE o) s y.2)
    mk8E natT ((Array.range 8).map fun i => match Lo.getD i none with
      | some j => (v.lookup j).getD (lit 0)
      | none => lit 0)
  let bV := ShareCommon.shareCommon' (body vs)
  let loE := listE optT (Lo.map optE)
  let bin := Expr.forallE `a natT (.forallE `b natT natT .default) .default
  let rhs := mkAppN (c0 ``GG) (vs ++ #[e7 "MM", fE, lit s, lit 3, lit 3, σE, x, loE])
  let close := fun (all : Bool) (e : Expr) => (e.abstract (vs.push x)) |> fun e =>
    [(`ad, bin), (`ml, bin), (`sr, bin), (`sl, bin), (`ld, bin), (`x, argT)].foldr (fun (n, t) e => if all then Expr.forallE n t e .default else .lam n t e .default) e
  -- one copy of the expression: `namV` with the operations as arguments
  let nV := mkAppN (e7 (nam ++ "V")) (vs.push x)
  addE (c7 (nam ++ "V")) (close true p3T) (close false bV)
  addT (c7 (nam ++ "_eqV")) (close true (eqE p3T nV rhs)) (close false (rfE p3T nV))
  addE (c7 nam) (.forallE `x argT p3T .default) (.lam `x argT (mkAppN (e7 (nam ++ "V")) (opsC.push (.bvar 0))) .default)
  let pf := .lam `x argT (mkAppN (e7 (nam ++ "_eqV")) (opsC.push (.bvar 0))) .default
  addT (c7 (nam ++ "_ok")) (mkAppN (c0 ``GOK) #[fE, lit s, lit 3, lit 3, σE, loE, e7 nam])
    (mkAppN (c0 ``GOK.of) #[fE, lit s, lit 3, lit 3, σE, loE, e7 nam, pf])

/-- `name : ∀ bs, lhs = P.map f rows` in portions of at most `mx` entries, for any type of entries. -/
partial def mapEq7 (name : String) (bs : List (Name × Expr)) (α β : Expr) (cnt n : Nat) (lhs f rows : Expr) (mx := 64) : CommandElabM Unit := do
  let vs := (Array.range bs.length).map fun i => Expr.bvar (bs.length - 1 - i)
  let rec go (k o st : Nat) (x p : Expr) : CommandElabM Expr := do
    let rhs := mkAppN (c0 ``P.map) #[α, β, f, lit k, p]
    if cnt / st ≤ mx || k == 0 then
      let t := s!"{name}_{st}_{o}"
      addT (c7 t) (foralls bs (eqE (pT β k) x rhs)) (lams bs (rfE (pT β k) rhs))
      return mkAppN (e7 t) vs
    else
      let h1 ← go (k - 1) o (2 * st) (.proj ``Prod 0 x) (.proj ``Prod 0 p)
      let h2 ← go (k - 1) (o + st) (2 * st) (.proj ``Prod 1 x) (.proj ``Prod 1 p)
      return mkAppN (c0 ``P.map_join) #[α, β, f, lit (k - 1), x, p, h1, h2]
  let pf ← go n 0 1 lhs rows
  addT (c7 name) (foralls bs (eqE (pT β n) lhs (mkAppN (c0 ``P.map) #[α, β, f, lit n, rows]))) (lams bs pf)

def belowE7 (name : String) (p : Expr) (n len : Nat) : CommandElabM Unit := do
  let mut pf := mkApp (c0 ``below_zero) p
  let mut a := 0
  while a < n do
    let l := min len (n - a)
    let t := s!"{name}_{a}"
    addT (c7 t) (isTrue (mkApp3 (c0 ``allR) p (lit a) (lit l))) rflB
    pf := mkApp5 (c0 ``below_add) p (lit a) (lit l) pf (e7 t)
    a := a + l
  addT (c7 name) (.forallE `t natT (.forallE `h (mkApp4 (mkConst ``LT.lt [0]) natT (c0 ``instLTNat) (.bvar 0) (lit n))
    (isTrue (.app p (.bvar 1))) .default) .default) pf

/-! ## Tables -/

/-- The machine `X`: `X_Bt{d}`, `X_BM`. -/
def staT (n' n : Nat) : Expr :=
  .forallE `g (.forallE `y p3T natT .default) (.forallE `Q (pT p3T n') (pT p4T n) .default) .default

/-- The table of file `d`: `X_A{d}` (arguments), `X_Z{d}` (application of `G`), `X_T{d} : T7 ...`. -/
def addTab7 (X : String) (d : Nat) : CommandElabM Unit := do
  let m ← m7 X
  let t0 ← IO.monoMsNow
  let c := cnt7 m d; let c' := cnt7 m (d+1); let n := depth c; let n' := depth c'
  let rows := e7 s!"{X}_Bt{d}"
  let o := opsE opsC
  -- arguments
  let gT := Expr.forallE `y p3T natT .default
  let bs := [(`g, gT), (`Q, pT p3T n')]
  let g := (Array.range c').map fun t => Expr.app (.bvar 1) (pth n' t (.bvar 0))
  let leaf := fun (i : Nat) =>
    let a := m.fn[d]![i]!.map fun l => rnd1 o m.sb (smE g l)
    treeE natT (fun τ => a[τ]!) (lit 0) 10 4 0 1
  let nA := s!"{X}_A{d}"
  addE (c7 nA) (staT n' n) (lams bs (treeE p4T leaf (leaf 0) c n 0 1))
  mapEq7 (nA ++ "_eq") bs brT p4T c n (mkApp2 (e7 nA) (.bvar 1) (.bvar 0)) (mkAppN (c0 ``argQ7) #[lit m.sb, lit n', .bvar 1, .bvar 0]) rows
  logT s!"{X}, table {d}, arguments" t0
  -- application
  let nZ := s!"{X}_Z{d}"
  let aT := pT p4T n
  let zs := (`G, Expr.forallE `x (pT p4T 3) p3T .default) :: (List.range 8).map fun i => (Name.mkSimple s!"a{i}", aT)
  let lf := fun (t : Nat) => Expr.app (.bvar 8) (mk8E p4T ((Array.range 8).map fun i => pth n t (.bvar (7 - i))))
  addE (c7 nZ) (foralls zs (pT p3T n)) (lams zs (treeE p3T lf (lf 0) (2 ^ n) n 0 1))
  let vs := (Array.range 9).map fun i => Expr.bvar (8 - i)
  let rhs := mkAppN (c0 ``zip8) (#[p4T, p3T, vs[0]!, lit n] ++ vs.extract 1 9)
  addT (c7 (nZ ++ "_eq")) (foralls zs (eqE (pT p3T n) (mkAppN (e7 nZ) vs) rhs)) (lams zs (rfE (pT p3T n) rhs))
  -- combinations
  let nY := s!"{X}_Y{d}"
  let ys := (`G, Expr.forallE `x (pT p3T 3) p3T .default) :: (List.range 8).map fun i => (Name.mkSimple s!"a{i}", pT p3T n)
  let lf := fun (t : Nat) => Expr.app (.bvar 8) (mk8E p3T ((Array.range 8).map fun i => pth n t (.bvar (7 - i))))
  addE (c7 nY) (foralls ys (pT p3T n)) (lams ys (treeE p3T lf (lf 0) (2 ^ n) n 0 1))
  let rhs := mkAppN (c0 ``zip8) (#[p3T, p3T, vs[0]!, lit n] ++ vs.extract 1 9)
  addT (c7 (nY ++ "_eq")) (foralls ys (eqE (pT p3T n) (mkAppN (e7 nY) vs) rhs)) (lams ys (rfE (pT p3T n) rhs))
  -- sizes
  let p := natLam `t (mkApp3 (c0 ``szB7) (lit m.sb) (lit c') (.proj ``Prod 1 (mkApp4 (c0 ``P.get) brT (lit n) rows (.bvar 0))))
  belowE7 s!"{X}_sz{d}" p c 64
  let hB := natLam `t (rfE (.forallE `τ natT lt2T .default) (mkApp2 (e7 s!"{X}_BM") (lit d) (.bvar 0)))
  let nn := #[lit n, lit n']
  addT (c7 s!"{X}_T{d}") (mkAppN (c0 ``T7) (nn ++ #[e7 s!"{X}_BM", lit m.sb, lit d, lit c, lit c', rows, e7 nA, e7 nZ]))
    (mkAppN (c0 ``T7.mk) (nn ++ #[e7 s!"{X}_BM", lit m.sb, lit d, lit c, lit c', rows, e7 nA, e7 nZ,
      mkAppN (c0 ``AOK.of) #[lit n, lit n', lit m.sb, rows, e7 nA, e7 (nA ++ "_eq")], e7 (nZ ++ "_eq"), hB, e7 s!"{X}_sz{d}", rflB]))
  logT s!"{X}, table {d}" t0

/-! ## Values at the end -/


def machOf (td : Nat) : String := if td < 3 then "E" else "I"
/-- The smaller machines for two checkers and castling: `Es`; for the types 3 to 5 the smallest one, `It`, is good enough. -/
def machP (td : Nat) : String := if td < 3 then "Es" else "It"
/-- The smallest machines for the surplus and the old term. -/
def machT (td : Nat) : String := machOf td ++ "t"

/-- A choice of factors: a list, or the surplus of a list over another one; with their names. -/
inductive Ph
  | fac (n : Name) (v : List (List (List Nat)))
  | sur (n nB : Name) (v vB : List (List (List Nat)))
  deriving Inhabited
def phX : Ph := .fac ``fX fX
def phXB : Ph := .fac ``fXB fXB
def phXS : Ph := .sur ``fX ``fXB fX fXB
def phM : Ph := .fac ``mX mX
def phMB : Ph := .fac ``mXB mXB
def phMS : Ph := .sur ``mX ``mXB mX mXB
def Ph.f : Ph → Nat → Nat → Nat → Nat
  | .fac _ v, g, td, n => facL v g td n
  | .sur _ _ v vB, g, td, n => surL v vB g td n
def Ph.e : Ph → Nat → Nat → Expr
  | .fac n _, g, td => mkApp3 (c0 ``facL) (c0 n) (lit g) (lit td)
  | .sur n nB _ _, g, td => mkApp4 (c0 ``surL) (c0 n) (c0 nB) (lit g) (lit td)
/-- Nothing from 28 on. -/
def Ph.big : Ph → Nat → Nat → CommandElabM Expr
  | .fac n _, g, td => apN ``facL_big [(`L, c0 n), (`g, lit g), (`td, lit td)] [rflB]
  | .sur n nB _ _, g, td => apN ``surL_big [(`L, c0 n), (`LB, c0 nB), (`g, lit g), (`td, lit td)] [rflB]

/-- Values at the end. -/
def topL (m : M7) (φ : Ph) (g td : Nat) : Array (Array Nat) :=
  let F := (Array.range 28).map (φ.f g td)
  m.top.map fun v => (Array.range 28).map fun n => (v[n]! * F[n]! * 2 ^ m.sig[n]! + 63) / 64

def packV (v : Array Nat) : Nat := (List.range 28).foldl (fun s n => s + (v[n]! * repN 8) <<< (1600 * n)) 0

/-- Values at the end for a group of the type of `M`'s king and a type of `D`'s king. -/
def addTopL (X nm : String) (φ : Ph) (g td : Nat) : CommandElabM Unit := do
  let m ← m7 X
  let t0 ← IO.monoMsNow
  let c := m.top.size; let n := depth c
  let v := topL m φ g td
  let p5 := pT natT 5
  let z := lit 0
  let l5 := fun (i : Nat) => treeE natT (fun j => lit v[i]![j]!) z 28 5 0 1
  addE (c7 (nm ++ "T")) (pT p5 n) (treeE p5 l5 (l5 0) c n 0 1)
  let l3 := fun (i : Nat) => mk8E natT (#[lit (packV v[i]!)] ++ Array.replicate 7 z)
  addE (c7 (nm ++ "V")) (pT p3T n) (treeE p3T l3 (l3 0) c n 0 1)
  addT (c7 (nm ++ "_k")) (isTrue (mkApp3 (c0 ``chkT) (lit n) (e7 (nm ++ "T")) (e7 (nm ++ "V")))) rflB
  addI (c7 (nm ++ "_c")) (← apN ``topB_all [(`n, lit n), (`m, lit c), (`T, e7 (nm ++ "T")), (`Q, e7 (nm ++ "V"))] [e7 (nm ++ "_k"), rflB])
  -- the numbers contain the factors and the values of the certificate
  let C := fun (s : String) => c0 (`Chess.C7 ++ Name.mkSimple X ++ Name.mkSimple s)
  let M := e7 (nm ++ "M")
  addE (c7 (nm ++ "M")) p5 (treeE natT (fun i => lit (φ.f g td i * 2 ^ m.sig[i]!)) z 28 5 0 1)
  let q := mkAppN (c0 ``chkA) #[M, lit n, C "L8", e7 (nm ++ "T")]
  addT (c7 (nm ++ "_o")) (isTrue q) rflB
  addT (c7 (nm ++ "_ok")) (mkAppN (c0 ``topOK) #[φ.e g td, C "sg", lit 80, lit 6, lit n, C "L8", e7 (nm ++ "T")])
    (← apN ``topOK.of [(`φ, φ.e g td), (`sg, C "sg"), (`M, M), (`n, lit n), (`V, C "L8"), (`T, e7 (nm ++ "T"))]
      [← φ.big g td, rflB, e7 (nm ++ "_o")])
  logT s!"values at the end {nm}" t0

/-- Good shapes, at most one checker: `top`. -/
def addTop7 (g td : Nat) : CommandElabM Unit := addTopL (machOf td) s!"top{g}{td}" phX g td
/-- Smallest machine, bad shapes, at most one checker: surplus `stop`, old term `btop`. -/
def addTopS (g td : Nat) : CommandElabM Unit := do
  addTopL (machT td) s!"stop{g}{td}" phXS g td
  addTopL (machT td) s!"btop{g}{td}" phXB g td
/-- Two checkers: patterns `mtop` and, with the larger factor for all shapes, `ztop`; surplus `xtop`, old term `ytop`. -/
def addTopM (g td : Nat) : CommandElabM Unit := do
  addTopL (machP td) s!"mtop{g}{td}" phM g td
  addTopL (machP td) s!"ztop{g}{td}" phMB g td
  addTopL (machT td) s!"xtop{g}{td}" phMS g td
  addTopL (machT td) s!"ytop{g}{td}" phMB g td
def phR (X : String) : Ph := .fac (cfg X).r (cfg X).rv
/-- For castling: `nw` rooks of `M`, `nb` rooks of `D` on given squares. -/
def addTopR (X : String) (nw nb : Nat) : CommandElabM Unit := addTopL X s!"rtop{X}{nw}{nb}" (phR X) nw nb

end Chess.R7.Gen
