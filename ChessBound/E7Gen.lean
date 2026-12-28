import ChessBound.E7Fast
import ChessBound.E7Pair
import ChessBound.R7RunGen
/-!
# Programs that write the runs for the positions with an en passant target

`R7Gen`, `R7PatGen`, `R7RunGen` for the functions of `E7Lump`; one run for the seven patterns (`auE`). Results: `e1_F R_df dr`. Nothing here is trusted.
-/

namespace Chess.R7.Ep.Gen
open Lean Elab Command Meta Chess Chess.Count Chess.R5 Chess.R6 Chess.R7 Chess.R7.Ep Chess.R5.Gen Chess.R6.Gen Chess.R7.Gen

def hcE (X : String) (topE flE : Expr) (k : Nat) : Expr := mkApp4 (c0 ``HC7) (e7 s!"{X}_BM") topE flE (lit k)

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

/-- File `d = 7 - k` for all blocks. -/
def stepP (X nam : String) (f0 : Fr) (flE topE : Expr) (af : AF) (v : Vb) (low : Bool) : CommandElabM Vb := do
  let m ← m7 X
  let d := 7 - v.k
  let c := cnt7 m d; let c' := cnt7 m (d+1); let n := depth c; let n' := depth c'
  let A := af.A
  let f := f0.base
  let fN := s!"{nam}_f{d}"
  addE (c7 fN) frT (frE f)
  let fld := Expr.app flE (lit d)
  addT (c7 (fN ++ "_eq")) (eqE frT (mkApp (c0 ``Fr.base) fld) (e7 fN)) (rfE frT (e7 fN))
  let mxE := listE lt2T (A.mx.map lpE)
  let mxT := lT lt2T
  -- combinations
  let H0 := hcE X topE flE v.k
  let mut Qs := v.Qs; let mut h := v.h; let mut L := v.L; let mut e := v.e; let mut en := v.en; let mut V := v.V
  unless A.mx.isEmpty do
    let s := bits (A.mx.foldl (fun a l => max a (l.map (·.1)).sum) 1)
    let N := A.mx.length
    if Qs.length > 8 then throwError "too many states"
    let r := List.replicate (8 - Qs.length) (mkApp (c0 ``zP) (lit n'))
    let Q8 := Qs ++ r
    let hp ← apN ``VecS.pad [(`n, lit n'), (`m, lit c'), (`e, e), (`L, lnE L), (`H, H0), (`Qs, qsE n' Qs), (`r, qsE n' r)] [h, rflB]
    let mut Qn : List Expr := []
    let nb := (N + 7) / 8
    let H := .lam `t natT (mkApp2 (c0 ``mixF) mxE (.app (H0.liftLooseBVars 0 1) (.bvar 0))) .default
    for b in List.range nb do
      let Lo := (List.range 8).map fun i => if 8 * b + i < N then some (8 * b + i) else none
      let xN := s!"{nam}_X{d}_{b}"
      addX xN s A.mx Lo
      addE (c7 s!"{nam}_M{d}_{b}") (ptrT n') (mkAppN (e7 s!"{X}_Y{d+1}") (#[e7 xN] ++ Q8.toArray))
      Qn := Qn ++ [e7 s!"{nam}_M{d}_{b}"]
    let mut hs : List (List Nat × Expr) := []
    for b in List.range nb do
      let Lo := (List.range 8).map fun i => if 8 * b + i < N then some (8 * b + i) else none
      let xN := s!"{nam}_X{d}_{b}"
      let Lb := Lo.filterMap id
      let hb ← apN ``mixBlk ([(`n, lit n'), (`m, lit c'), (`s, lit s), (`e, e), (`L, lnE L), (`L', lnE Lb), (`H, H0), (`mx, mxE), (`Y, e7 s!"{X}_Y{d+1}"),
        (`F, e7 xN), (`Lo, listE optT (Lo.map optE)), (`Qs, qsE n' Qn), (`b, lit b)] ++ (List.range 8).map fun i => (Name.mkSimple s!"Q{i}", Q8[i]!))
        [e7 s!"{X}_Y{d+1}_eq", e7 (xN ++ "_ok"), hp, rflB, mkApp2 (mkConst ``Eq.refl [1]) (c0 ``Bool) (c0 ``false), rflB,
          rfE (ptrT n') Qn[b]!, rflB, rflB]
      hs := hs ++ [(Lb, hb)]
    let V' := mkApp2 (c0 ``VB) (lit n') (qsE n' Qn)
    let (L1, h1) ← joinE (c0 ``Pb7) (lit c') V' H (mulP e s) hs
    Qs := Qn; h := h1; L := L1; e := mulP e s; en := en * 2 ^ s; V := mixN s A.mx V
  -- the file
  let L0 := af.bs.toList.flatMap fun B => B.Lo.filterMap id
  let W ← tim 0 (do let W ← stepNB m d f L0 V (8 * af.bs.size); if (W[0]!.getD 0 0) == 1 then { logT "" 0 }; return W)
  let s0 := Nat.log2 f.gr + 1
  -- a stored vector gets as many bits as possible
  let s := if low then min s0 (maxBits W - 128) else s0
  let δ := s0 - s
  let mut Qn : List Expr := []
  for b in List.range af.bs.size do
    let B := af.bs[b]!
    let gN := s!"{nam}_G{d}_{b}"
    let mx := B.src.foldl max 0
    let sg := (List.range (mx + 1)).map fun j => (B.src.idxOf? j).getD 0
    let σE := .lam `j natT (mkApp4 (mkConst ``List.getD [0]) natT (lnE sg) (.bvar 0) (lit 0)) .default
    tim 2 (addG gN f (e7 fN) s (fun j => sg.getD j 0) σE B.Lo)
    let args := (List.range 8).map fun i =>
      let j := B.src.getD i (B.src.headD 0)
      mkApp2 (e7 s!"{X}_A{d}") (p3 (j % 8)) (Qs[j / 8]!)
    addE (c7 s!"{nam}_Q{d}_{b}") (ptrT n) (mkAppN (e7 s!"{X}_Z{d}") (#[e7 gN] ++ args.toArray))
    Qn := Qn ++ [e7 s!"{nam}_Q{d}_{b}"]
  let H := hcE X topE flE (v.k + 1)
  let Vx := mkApp2 (c0 ``VB) (lit n') (qsE n' Qs)
  let mut hs : List (List Nat × Expr) := []
  for b in List.range af.bs.size do
    let B := af.bs[b]!
    let gN := s!"{nam}_G{d}_{b}"
    let mx := B.src.foldl max 0
    let sg := (List.range (mx + 1)).map fun j => (B.src.idxOf? j).getD 0
    let σE := .lam `j natT (mkApp4 (mkConst ``List.getD [0]) natT (lnE sg) (.bvar 0) (lit 0)) .default
    let Lb := B.Lo.filterMap id
    let js := (List.range 8).map fun i => B.src.getD i (B.src.headD 0)
    let ent := fun (j : Nat) => Expr.app (p3 (j % 8)) (mkApp4 (c0 ``P.get) p3T (lit n') Qs[j / 8]! (.bvar 0))
    let hS := Expr.lam `t natT (andRfl (js.map ent)) .default
    let hb ← apN ``T7.blk ([(`n, lit n), (`n', lit n'), (`B, e7 s!"{X}_BM"), (`sb, lit m.sb), (`m, lit c), (`m', lit c'), (`rows, e7 s!"{X}_Bt{d}"),
      (`StA, e7 s!"{X}_A{d}"), (`Z, e7 s!"{X}_Z{d}"), (`k, lit v.k), (`top, topE), (`fl, flE), (`f, e7 fN), (`mx, mxE), (`L, lnE Lb), (`L', lnE L),
      (`Lo, listE optT (B.Lo.map optE)), (`s, lit s), (`δ, lit δ), (`e, e), (`G, e7 gN), (`V, Vx), (`σ, σE), (`T, lnE B.T), (`Qs, qsE n Qn), (`b, lit b)]
      ++ (List.range 8).flatMap fun i => [(Name.mkSimple s!"g{i}", p3 (js[i]! % 8)), (Name.mkSimple s!"Q{i}", Qs[js[i]! / 8]!), (Name.mkSimple s!"c{i}", lit js[i]!)])
      [e7 s!"{X}_T{d}", e7 (fN ++ "_eq"), rfE mxT mxE, h, e7 (gN ++ "_ok"), rflB, hS, rflB, rfE (ptrT n) Qn[b]!, rflB]
    hs := hs ++ [(Lb, hb)]
  let e' := mulP e (m.sb + s)
  let (L1, h1) ← joinE (mkApp2 (c0 ``Nat.add) (c0 ``Pb7) (lit δ)) (lit c) (mkApp2 (c0 ``VB) (lit n) (qsE n Qn)) H e' hs
  let V' ← tim 0 (do let V' := rndA s W; if (V'[0]!.getD 0 0) == 1 then { logT "" 0 }; return V')
  return Vb.mk Qn h1 L1 e' (en * 2 ^ (m.sb + s)) V' (v.k + 1) δ ""
where
  andRfl : List Expr → Expr
    | [] => c0 ``True.intro
    | [x] => rfE natT x
    | x :: l => mkApp4 (c0 ``And.intro) (eqE natT x x) (andT l) (rfE natT x) (andRfl l)
  andT : List Expr → Expr
    | [] => c0 ``True
    | [x] => eqE natT x x
    | x :: l => mkApp2 (c0 ``And) (eqE natT x x) (andT l)

/-- Stores all blocks. -/
def storeB (X nam : String) (topE flE : Expr) (v : Vb) (keep : Nat := Nv.keepB) : CommandElabM Vb := do
  let m ← m7 X
  let d := 8 - v.k
  let c := cnt7 m d; let n := depth c
  let mut Qn : List Expr := []
  let nb := v.Qs.length
  let (lv, new) ← tim 1 (do let l := packLeaves (v.V.flatMap fun x => (Array.range (8 * nb)).map fun j => x.getD j 0) keep; if l.1.size == 1 then { logT "" 0 }; return l)
  for b in List.range nb do
    let l3 := fun (i : Nat) => mk8E natT ((Array.range 8).map fun j => lv[8 * nb * i + 8 * b + j]!)
    tim 3 (addE (c7 s!"{nam}_{b}") (ptrT n) (treeE p3T l3 (l3 0) c n 0 1))
    Qn := Qn ++ [e7 s!"{nam}_{b}"]
    tim 4 (addT (c7 s!"{nam}_{b}_c") (isTrue (mkApp3 (c0 ``Chess.R7.ge8) (lit n) v.Qs[b]! (e7 s!"{nam}_{b}"))) rflB)
  let mut pf := mkApp (c0 ``Ges.nil) (lit n)
  for i in List.range v.Qs.length do
    let b := v.Qs.length - 1 - i
    pf := mkAppN (c0 ``Ges.cons) #[lit n, v.Qs[b]!, Qn[b]!, qsE n (v.Qs.drop (b + 1)), qsE n (Qn.drop (b + 1)), e7 s!"{nam}_{b}_c", pf]
  let H := hcE X topE flE v.k
  let h ← apN ``VecP.ges [(`p, mkApp2 (c0 ``Nat.add) (c0 ``Pb7) (lit v.δ)), (`n, lit n), (`m, lit c), (`L, lnE v.L), (`Qs, qsE n v.Qs), (`Qs', qsE n Qn), (`H, H), (`e, v.e), (`e', lit v.en)] [v.h, pf, rflB, rflB, rflB]
  addT (c7 (nam ++ "_ok")) (mkAppN (c0 ``VecS) #[lit c, lnE v.L, mkApp2 (c0 ``VB) (lit n) (qsE n Qn), H, lit v.en]) h
  let V := (Array.range v.V.size).map fun i => (Array.range (8 * nb)).map fun j => new[8 * nb * i + j]!
  return { v with Qs := Qn, h := e7 (nam ++ "_ok"), e := lit v.en, V, δ := 0 }

/-- What a run is about: kings, value, factors, unit, weights. -/
structure RunX where
  (F R df dr : Nat)
  (val E W : Expr)
  K : Nat

/-- `far`: files from `df + far` on do not depend on the square of `D`'s king, they are those of the square `100 0`. `stAll`: number of evaluations
after which a vector is stored. -/
structure Fam where
  rx : Nat → Nat → RunX
  X : String
  top : String
  nm : String
  ph : Ph
  fl : Nat → Nat → Nat → Fr
  flE : Nat → Nat → Expr
  far : Nat
  af : Nat → Nat → Nat → AF
  lim : Nat
  /-- bits that are kept in a stored vector -/
  keep : Nat := Nv.keepB

def Fam.topE (φ : Fam) : CommandElabM Expr := return mkApp2 (c0 ``topG) (lit (depth (← m7 φ.X).top.size)) (e7 (φ.top ++ "T"))

/-- Vector at the end. -/
def topVcF (φ : Fam) (g td : Nat) (flE : Expr) : CommandElabM Vb := do
  let m ← m7 φ.X
  let c := m.top.size; let n := depth c
  let h0 ← apN ``VecS.top [(`n, lit n), (`m, lit c), (`B, e7 s!"{φ.X}_BM"), (`fl, flE), (`T, e7 (φ.top ++ "T")), (`Q, e7 (φ.top ++ "V"))] [e7 (φ.top ++ "_c")]
  let h1 ← apN ``VecS.toB [(`n, lit n), (`m, lit c), (`e, lit 1), (`Q, e7 (φ.top ++ "V")), (`H, hcE φ.X (← φ.topE) flE 0)] [h0]
  let V0 := (topL m φ.ph g td).map fun v => #[Chess.R7.Gen.packV v] ++ Array.replicate 7 0
  return Vb.mk [e7 (φ.top ++ "V")] h1 [0] (lit 1) 1 V0 0 0 ""

/-- The file `d` of `flE` is the file written out for the run `nam`. -/
def addFile (n nam : String) (flE : Expr) (d : Nat) : CommandElabM Unit :=
  addT (c7 n) (eqE frT (.app flE (lit d)) (e7 s!"{nam}_f{d}")) (rfE frT (e7 s!"{nam}_f{d}"))

/-- The files `7 .. lo` of a family. -/
def famShared (φ : Fam) (g td : Nat) (lo : Nat) : CommandElabM (Array (Option Vb)) := do
  let flE := φ.flE 100 0
  let topE ← φ.topE
  let nam := s!"{φ.nm}_t{td}"
  let mut v ← topVcF φ g td flE
  let mut out : Array (Option Vb) := (Array.replicate 9 none).set! 8 (some v)
  for k in List.range (8 - lo) do
    let d := 7 - k
    v ← stepP φ.X nam (φ.fl 100 0 d) flE topE (φ.af 100 0 d) v true
    v ← storeB φ.X s!"{nam}_V{d}" topE flE v φ.keep
    addFile s!"{nam}_F{d}" nam flE d
    out := out.set! d (some { v with nmF := nam })
  return out

initialize shRef : IO.Ref (Std.HashMap String Vb) ← IO.mkRef {}
/-- The vector before file `b` of the family for `D`'s king at `100 0`, made when it is needed. -/
partial def topShared (φ : Fam) (g td b : Nat) (key : String := "") : CommandElabM Vb := do
  let k := s!"{φ.nm}_{φ.top}_{key}_{b}"
  if let some v := (← shRef.get)[k]? then return v
  let flE := φ.flE 100 0
  let v ← if b == 8 then topVcF φ g td flE else do
    let v0 ← topShared φ g td (b + 1) key
    let topE ← φ.topE
    let nam := s!"{φ.nm}{key}_t{td}"
    let v ← stepP φ.X nam (φ.fl 100 0 b) flE topE (φ.af 100 0 b) v0 true
    addFile s!"{nam}_F{b}" nam flE b
    let v ← storeB φ.X s!"{nam}_V{b}" topE flE v φ.keep
    pure { v with nmF := nam }
  shRef.modify (·.insert k v)
  return v

/-- The result of a run: `nam_x : OK → RunE ... X`, returns `X`. -/
def finRun (X top nam : String) (sh : RunX) (g td : Nat) (φ : Ph) (topE flE Vx x : Expr) (p : Expr) (L : List Nat) (h e : Expr) (en val : Nat) : CommandElabM Nat := do
  let m ← m7 X
  let j := L.headD 0
  let c := cnt7 m 0
  tim 4 <| addT (c7 (nam ++ "_v")) (isTrue (mkApp2 (c0 ``Nat.beq) x (lit val))) rflB
  let f7 ← apN ``VecS.fin [(`p, p), (`m, lit c), (`L, lnE L), (`V, Vx), (`H, hcE X topE flE 8), (`e, e), (`v, lit val), (`j, lit j)]
    [h, mkApp3 (c0 ``Nat.le_of_ble_eq_true) (lit 1) (lit c) rflB, mkApp3 (mkConst ``List.Mem.head [0]) natT (lit j) (lnE (L.drop 1)),
      mkApp3 (c0 ``Nat.eq_of_beq_eq_true) x (lit val) (e7 (nam ++ "_v"))]
  let E := 2 ^ (7 * m.sb + m.ua); let E' := 2 ^ m.f1
  let X0 := E' * 64 * (en * val) / E
  addT (c7 (nam ++ "_fl")) (isTrue (mkApp (c0 ``flB) (.lam `P natT (mkAppN (c0 ``file1E) #[lit sh.F, lit sh.R, lit sh.df, lit sh.dr, sh.E, sh.W, .app (c0 ``codeE) (.bvar 0)]) .default))) rflB
  let C := fun (s : String) => c0 (`Chess.C7 ++ Name.mkSimple X ++ Name.mkSimple s)
  let phi := φ.e g td
  let cE := c0 (cfg X).c
  let n := lit (depth m.top.size)
  let ble := fun (a b : Nat) => mkApp3 (c0 ``Nat.le_of_ble_eq_true) (lit a) (lit b) rflB
  let pf ← apN ``Mach7.run [(`c, cE), (`K, lit 112), (`sg, C "sg"), (`φ, phi), (`w, lit 80), (`lam, lit 6), (`n, n), (`V, C "L8"), (`B, e7 s!"{X}_BM"),
    (`E, lit E), (`E', lit E'), (`T, e7 (top ++ "T")), (`F, lit sh.F), (`R, lit sh.R), (`df, lit sh.df), (`dr, lit sh.dr), (`EE, sh.E), (`W, sh.W), (`e, e), (`v, lit val), (`X, lit X0)]
    [.bvar 0, e7 (top ++ "_ok"), e7 (nam ++ "_fl"), f7, ble X0 X0]
  let hv := mkApp (c0 ``Hv) (mkApp3 (c0 ``hF) phi cE (lit 112))
  let ty := mkAppN (c0 ``RunE) #[lit sh.F, lit sh.R, lit sh.df, lit sh.dr, sh.val, sh.E, lit sh.K, hv, lit X0]
  addT (c7 (nam ++ "_x")) (.forallE `M (C "OK") ty .default) (.lam `M (C "OK") pf .default)
  return X0

/-- One pair of a family, from the shared vectors. -/
def famPair (φ : Fam) (g td df dr : Nat) (sh : Array (Option Vb)) : CommandElabM Nat := do
  let X := φ.X
  let m ← m7 X
  let flE := φ.flE df dr
  let nam := s!"{φ.nm}_{df}{dr}"
  let topE ← φ.topE
  let b := min 8 (df + φ.far)
  let some v0 := sh[b]! | throwError "no shared vector"
  let c := cnt7 m b
  -- the files behind the shared vector
  let fl0 := φ.flE 100 0
  let mut hf := mkApp2 (c0 ``FEq.zero) fl0 flE
  for k in List.range (8 - b) do
    let d := 7 - k
    addFile s!"{nam}_E{d}" v0.nmF flE d
    hf := mkAppN (c0 ``FEq.succ) #[lit k, fl0, flE, e7 s!"{v0.nmF}_f{d}", hf, e7 s!"{v0.nmF}_F{d}", e7 s!"{nam}_E{d}"]
  let h := mkAppN (c0 ``VecS.congrF) #[c0 ``Pb7, lit c, lnE v0.L, mkApp2 (c0 ``VB) (lit (depth c)) (qsE (depth c) v0.Qs), e7 s!"{X}_BM", topE, fl0, flE, lit v0.k, v0.e, v0.h, hf]
  let mut v := { v0 with h }
  let mut acc := 0
  let ev := fun (d : Nat) => ((φ.af df dr d).bs.toList.map fun B => (B.Lo.filterMap id).length).sum
  for k in List.range b do
    let d := b - 1 - k
    let n := ev d; let nx := if d == 0 then 0 else ev (d - 1)
    acc := acc + n
    let low := d ≥ 1 && (acc ≥ φ.lim || acc + nx > φ.lim)
    v ← stepP X nam (φ.fl df dr d) flE topE (φ.af df dr d) v low
    if low then
      acc := 0
      v ← storeB X s!"{nam}_V{d}" topE flE v φ.keep
    logT s!"{nam} file {d}, evaluations {n}{if low then ", stored" else ""}" 0
  logT s!"{nam}: ms for numbers, packing, functions, tables, checks {← tmRef.get}" 0
  tmRef.set (Array.replicate 6 0)
  let j := v.L.headD 0
  let val := dsN7 v.V[0]![j]!
  let c := cnt7 m 0
  let Vx := mkApp2 (c0 ``VB) (lit (depth c)) (qsE (depth c) v.Qs)
  let x := mkApp (c0 ``dsum7) (mkApp4 (c0 ``VB) (lit (depth c)) (qsE (depth c) v.Qs) (lit j) (lit 0))
  finRun X φ.top nam (φ.rx df dr) g td φ.ph topE flE Vx x (mkApp2 (c0 ``Nat.add) (c0 ``Pb7) (lit v.δ)) v.L v.h v.e v.en val

/-- The states of a file as one block, without combinations. -/
def oneBk (f : Fr) (L : List Nat) : AF :=
  -- inner states, closed under the cells
  let T0 := (L.flatMap fun j => f.inn.getD j []).eraseDups
  let T := f.cs.foldl (fun T c => (T ++ T.flatMap fun s => (c.tm s).map Tm.j).eraseDups) T0
  let T := f.cs.foldl (fun T c => (T ++ T.flatMap fun s => (c.tm s).map Tm.j).eraseDups) T
  let src := (T.filterMap fun s => f.out.getD s none).eraseDups
  { A := { cd := L.map fun _ => [], inn := f.inn, out := f.out, mx := [] }
    bs := #[{ Lo := (List.range 8).map fun j => if L.contains j then some j else none, T, src }] }

/-- Applied constant with numbers. -/
def nmE' (f : Name) (l : List Nat) : Expr := mkAppN (c0 f) (l.map lit).toArray
def eB : Nat := 16
def cstE (e : Nat) : Expr := .lam `f natT (.lam `r natT (lit e) .default) .default

/-- A value of an officer with its unit, expression and proof of `ValOK`. -/
structure Va where
  nm : String
  val : Of → Nat
  K : Nat
  e : Expr
  ok : Expr
def vaC (td p q : Nat) (X : Bool) : Va :=
  { nm := s!"C{if X then 1 else 0}", val := valC td p q X, K := 1000 * (p * q), e := .app (nmE' ``valC [td, p, q]) (boolE X), ok := .app (nmE' ``valC_ok [td, p, q]) (boolE X) }
def vaU (td z : Nat) : Va := { nm := "U", val := valU td z, K := 1000 * z, e := nmE' ``valU [td, z], ok := nmE' ``valU_ok [td, z] }

def cdiv (a b : Nat) : Nat := (a + b - 1) / b

/-- Value of a family without the kernel, one state: number and exponent. -/
def runNum (φ : Fam) (g td df dr : Nat) : CommandElabM (Nat × Nat) := do
  let m ← m7 φ.X
  let mut V := (topL m φ.ph g td).map fun v => #[Chess.R7.Gen.packV v]
  let mut e := 0
  for k in List.range 8 do
    let f := φ.fl df dr (7 - k)
    let W ← stepNB m (7 - k) f [0] V 1
    let s := min (Nat.log2 f.gr + 1) (maxBits W - 128)
    V := rndA s W
    e := e + m.sb + s
  return (dsN7 V[0]![0]!, e)


def phE : Ph := .fac ``fE fE
def phEB : Ph := .fac ``fEB fEB
def phES : Ph := .sur ``fE ``fEB fE fEB
/-- Machine for the values, small machine for the surplus and the old term. -/
def mP : String := "P"
def mPt : String := "Pt"

/-- Values at the end: `etop` good shapes, `eBtop` the larger factor for all shapes, small machine: `estop` surplus, `ebtop` old term. -/
def addTopE (g td : Nat) : CommandElabM Unit := do
  Chess.R7.Gen.addTopL mP s!"etop{g}{td}" phE g td
  Chess.R7.Gen.addTopL mP s!"eBtop{g}{td}" phEB g td
  Chess.R7.Gen.addTopL mPt s!"estop{g}{td}" phES g td
  Chess.R7.Gen.addTopL mPt s!"ebtop{g}{td}" phEB g td

def exE (td df dr : Nat) : Nat → Nat → Nat := cellEN 1 df dr td

/-- A run with the patterns: machine, name of the values at the end, value of an officer, factors. -/
def famE (F R : Nat) (X top nm : String) (ph : Ph) (val : Of → Nat) (valE : Expr) (K : Nat) (E : Nat → Nat → Nat → Nat → Nat) (EE : Nat → Nat → Expr) (lim keep : Nat) : Fam :=
  let W := fun (df dr : Nat) => mkAppN (c0 ``WV) #[valE, EE df dr, lit K, lit df, lit dr]
  let fl := fun (df dr d : Nat) => fileA F R df dr (E df dr) (WV val (E df dr) K df dr) d
  { X, top, nm := s!"{nm}{F}{R}", ph, far := 3, lim, keep
    rx := fun df dr => { F, R, df, dr, val := valE, E := EE df dr, W := W df dr, K }
    fl, flE := fun df dr => mkAppN (c0 ``fileA) #[lit F, lit R, lit df, lit dr, EE df dr, W df dr]
    af := fun df dr d => oneBk (fl df dr d) (if d == 0 then [0] else if d == 7 then [1, 2] else [0, 1, 2]) }

/-- Good shapes, exact weights; `big`: with the larger factor. -/
def famEG (F R td : Nat) (big : Bool) : Fam :=
  let g := grp6 (ktyp F R)
  famE F R mP (if big then s!"eBtop{g}{td}" else s!"etop{g}{td}") (if big then "EB" else "EG") (if big then phEB else phE) (val0 td) (nmE' ``val0 [td]) 1000
    (fun df dr => cellEN 1 df dr td) (fun df dr => nmE' ``cellEN [1, df, dr, td]) 12 Nv.keepB
/-- Surplus and old term. -/
def famET (F R td : Nat) (v : Va) (sur : Bool) : Fam :=
  let g := grp6 (ktyp F R)
  famE F R mPt ((if sur then "estop" else "ebtop") ++ s!"{g}{td}") s!"ET{v.nm}" (if sur then phES else phEB) v.val v.e v.K (fun _ _ _ _ => eB) (fun _ _ => cstE eB) 24 6

def pqE : Nat × Nat := (4, 1)
def zE : Nat := 4

/-- Shared vector for `D`'s king with the last files that do not depend on it, and the run. -/
def runE (ψ : Fam) (g td df dr : Nat) (key : String) : CommandElabM Nat := do
  let b := min 8 (df + ψ.far)
  famPair ψ g td df dr ((Array.replicate 9 none).set! b (some (← topShared ψ g td b key)))

/-- `e1_F R_df dr : Tab1 → OK → OK → CardLE (PosE ...) v`. -/
def addE1 (F R df dr : Nat) (big : Bool) : CommandElabM Nat := do
  let td := ktyp df dr
  let g := grp6 (ktyp F R)
  let φ := famEG F R td big
  let x ← runE φ g td df dr ""
  let eb := EwB F R df dr eB; let e0 := PP (eK7 (cellEN 1 df dr td) F R df dr)
  let z := zE
  let ψU := famET F R td (vaU td z) false
  let u ← runE ψU g td df dr s!"z{z}"
  let ok := fun (X : String) => c0 (`Chess.C7 ++ Name.mkSimple X ++ `OK)
  let nam := s!"e1_{F}{R}_{df}{dr}"
  let T := mkAppN (c0 ``Tab1) #[lit 0, lit 6, c0 ``fE, c0 ``fEB, c0 ``c7I]
  let H := fun (φ : Ph) => mkApp (c0 ``Hv) (mkApp3 (c0 ``hF) (φ.e g td) (c0 ``c7I) (lit 112))
  let _ := H
  let base := [(`F, lit F), (`R, lit R), (`df, lit df), (`dr, lit dr), (`z, lit z), (`E0, lit e0), (`e, lit eB), (`K, lit 112), (`LB, c0 ``fEB), (`g, lit g), (`c, c0 ``c7I),
    (`X, lit x), (`U, lit u)]
  let run := fun (ψ : Fam) (i : Nat) => Expr.app (e7 s!"{ψ.nm}_{df}{dr}_x") (.bvar i)
  let at_ := fun (L : Expr) (h : Expr) => apN ``Tab1.at [(`lo, lit 0), (`hi, lit 6), (`L, L), (`LB, c0 ``fEB), (`c, c0 ``c7I), (`tm, lit (ktyp F R)), (`td, lit td)] [h, rflB]
  let add := fun (v : Nat) (pf : Expr) => do
    let ty := mkApp3 (mkConst ``Chess.Count.CardLE [0]) (mkApp2 (mkConst ``Prod [0, 0]) natT (c0 ``Board)) (mkAppN (c0 ``PosE) #[lit F, lit R, lit df, lit dr]) (lit v)
    addT (c7 nam) (.forallE `T T (.forallE `M (ok mP) (.forallE `M' (ok mPt) ty .default) .default) .default)
      (.lam `T T (.lam `M (ok mP) (.lam `M' (ok mPt) pf .default) .default) .default)
  if big then
    let v := cdiv (32 * z * eb * x + 6 * e0 * u) (2 ^ 25 * 2 ^ 112 * z * e0 * eb)
    let pf ← apN ``E1B_pair (base ++ [(`v, lit v)]) [← at_ (c0 ``fEB) (mkApp (c0 ``Tab1.big) (.bvar 2)), run φ 1, run ψU 0, rflB, rflB, rflB]
    add v pf
    logT s!"{nam} {v} larger factor for all shapes; old term {1000000 * 6 * e0 * u / (32 * z * eb * x)} ppm" 0
    return v
  else
    let (p, q) := pqE
    let ψ := fun (X : Bool) => famET F R td (vaC td p q X) true
    let yT ← runE (ψ true) g td df dr s!"p{p}q{q}"
    let yF ← runE (ψ false) g td df dr s!"p{p}q{q}"
    let v := cdiv (32 * p * z * eb * x + 32 * q * z * e0 * yT + 32 * q * z * e0 * yF + 6 * p * e0 * u) (2 ^ 25 * 2 ^ 112 * p * z * e0 * eb)
    let pf ← apN ``E1_pair (base ++ [(`v, lit v), (`L, c0 ``fE), (`p, lit p), (`q, lit q), (`YT, lit yT), (`YF, lit yF)])
      [← at_ (c0 ``fE) (.bvar 2), run φ 1, run (ψ true) 0, run (ψ false) 0, run ψU 0, rflB, rflB, rflB]
    add v pf
    logT s!"{nam} {v} surplus {1000000 * q * e0 * (yT + yF) / (p * eb * x)} ppm, {p}/{q}; old term {1000000 * 6 * e0 * u / (32 * z * eb * x)} ppm" 0
    return v

/-- Pairs with a value below this get the larger factor for all shapes (0: never). -/
def bigE : Bool := false

/-- All squares of `D`'s king of the types `tds` for one square of `M`'s king. -/
def addSqE (F R : Nat) (tds : List Nat) (only : List Nat := []) : CommandElabM Unit := do
  let t0 ← IO.monoMsNow
  for td in tds do
    for i in List.range 64 do
      if ktyp (i / 8) (i % 8) == td && !adjK F R (i / 8) (i % 8) && (only.isEmpty || only.contains i) then
        discard <| addE1 F R (i / 8) (i % 8) bigE
        logT s!"  pair {F}{R} {i / 8}{i % 8} done" t0

elab "e7_top " g:num t:num : command => addTopE g.getNat t.getNat
elab "e7_s " f:num r:num ts:num+ : command => addSqE f.getNat r.getNat (ts.toList.map (·.getNat))
elab "e7_test " f:num r:num a:num b:num g:num : command => do discard <| addE1 f.getNat r.getNat a.getNat b.getNat (g.getNat == 1)

end Chess.R7.Ep.Gen
