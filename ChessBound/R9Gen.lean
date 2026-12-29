import ChessBound.R9PIface
import ChessBound.E7Gen
import ChessBound.R9CGen
/-!
# Programs that write the main runs of stage C

`E7Gen` for the files `W.fileK`: at most one checker, no pawn that attacks a king from a marked square, or the file has at least three pawns. The surplus and the old
term are the runs of `R7RunGen`. Results: `w1_F R_df dr`. Nothing here is trusted.
-/

namespace Chess.R7.Ep.WGen
open Lean Elab Command Meta Chess Chess.Count Chess.R5 Chess.R6 Chess.R7 Chess.R7.Ep Chess.R5.Gen Chess.R6.Gen Chess.R7.Gen

/-- The squares of the kings of a family of files, from its expression. -/
def sqOf (flE : Expr) : Nat × Nat × Nat × Nat :=
  let a := flE.getAppArgs
  let n := fun (i : Nat) => match a[a.size - 4 + i]! with
    | .lit (.natVal k) => k
    | e => (e.getAppArgs[1]!.rawNatLit?).getD 0
  (n 0, n 1, n 2, n 3)
def sqE (flE : Expr) : Array Expr := let a := flE.getAppArgs; a.extract (a.size - 4) a.size
/-- File of the forced pawn, for the files of a pawn run. -/
def pwQ (flE : Expr) : Option Expr :=
  let a := flE.getAppArgs
  if flE.isAppOf ``W.fileP || flE.isAppOf ``W.fileP1 then some a[a.size - 5]! else none
/-- The machine of file `d`. -/
def xF (X : String) (flE : Expr) (d : Nat) : String :=
  match pwQ flE with
  | some (.lit (.natVal q)) => if d == q then X ++ "z" else X
  | _ => let (F, R, df, dr) := sqOf flE; if W.fD F R df dr d then X ++ "f" else X
def bmE (X : String) (flE : Expr) : Expr :=
  match pwQ flE with
  | some q => mkApp3 (c0 ``W.BZ) q (e7 s!"{X}_BM") (e7 s!"{X}z_BM")
  | none => mkAppN (c0 ``W.BK) (#[e7 s!"{X}_BM", e7 s!"{X}f_BM"] ++ sqE flE)
def hcE (X : String) (topE flE : Expr) (k : Nat) : Expr := mkApp4 (c0 ``HC7) (bmE X flE) topE flE (lit k)

/-- File `d = 7 - k` for all blocks. -/
def stepP (X nam : String) (f0 : Fr) (flE topE : Expr) (af : AF) (v : Vb) (low : Bool) : CommandElabM Vb := do
  let d := 7 - v.k
  let X' := xF X flE d
  let m ← m7 X'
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
    tim 2 (Chess.R7.Ep.Gen.addG gN f (e7 fN) s (fun j => sg.getD j 0) σE B.Lo)
    let args := (List.range 8).map fun i =>
      let j := B.src.getD i (B.src.headD 0)
      mkApp2 (e7 s!"{X'}_A{d}") (p3 (j % 8)) (Qs[j / 8]!)
    addE (c7 s!"{nam}_Q{d}_{b}") (ptrT n) (mkAppN (e7 s!"{X'}_Z{d}") (#[e7 gN] ++ args.toArray))
    Qn := Qn ++ [e7 s!"{nam}_Q{d}_{b}"]
  let H := hcE X topE flE (v.k + 1)
  let Vx := mkApp2 (c0 ``VB) (lit n') (qsE n' Qs)
  let bmf := e7 s!"{X'}_BM"
  let rowT := Expr.forallE `t natT (.forallE `τ natT lt2T .default) .default
  let hT ← apN ``W.T7.congr [(`n, lit n), (`n', lit n'), (`B, bmf), (`B1, bmE X flE), (`sb, lit m.sb), (`d, lit d), (`m, lit c), (`m', lit c'), (`rows, e7 s!"{X'}_Bt{d}"),
    (`StA, e7 s!"{X'}_A{d}"), (`Z, e7 s!"{X'}_Z{d}")] [e7 s!"{X'}_T{d}", rfE rowT (.app bmf (lit d))]
  addI (c7 s!"{nam}_T{d}") hT
  let hT := e7 s!"{nam}_T{d}"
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
    let hb ← apN ``T7.blk ([(`n, lit n), (`n', lit n'), (`B, bmE X flE), (`sb, lit m.sb), (`m, lit c), (`m', lit c'), (`rows, e7 s!"{X'}_Bt{d}"),
      (`StA, e7 s!"{X'}_A{d}"), (`Z, e7 s!"{X'}_Z{d}"), (`k, lit v.k), (`top, topE), (`fl, flE), (`f, e7 fN), (`mx, mxE), (`L, lnE Lb), (`L', lnE L),
      (`Lo, listE optT (B.Lo.map optE)), (`s, lit s), (`δ, lit δ), (`e, e), (`G, e7 gN), (`V, Vx), (`σ, σE), (`T, lnE B.T), (`Qs, qsE n Qn), (`b, lit b)]
      ++ (List.range 8).flatMap fun i => [(Name.mkSimple s!"g{i}", p3 (js[i]! % 8)), (Name.mkSimple s!"Q{i}", Qs[js[i]! / 8]!), (Name.mkSimple s!"c{i}", lit js[i]!)])
      [hT, e7 (fN ++ "_eq"), rfE mxT mxE, h, e7 (gN ++ "_ok"), rflB, hS, rflB, rfE (ptrT n) Qn[b]!, rflB]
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
  let h0 ← apN ``VecS.top [(`n, lit n), (`m, lit c), (`B, bmE φ.X flE), (`fl, flE), (`T, e7 (φ.top ++ "T")), (`Q, e7 (φ.top ++ "V"))] [e7 (φ.top ++ "_c")]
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
  if let some q := pwQ flE then
    let x := W.xQ sh.F sh.R (q.rawNatLit?.getD 0)
    addT (c7 (nam ++ "_fl")) (isTrue (mkApp2 (c0 ``W.flP) (lit x) flE)) rflB
    let C := fun (s : String) => c0 (`Chess.C7 ++ Name.mkSimple X ++ Name.mkSimple s)
    let phi := φ.e g td
    let cE := c0 (cfg X).c
    let n := lit (depth m.top.size)
    let ble := fun (a b : Nat) => mkApp3 (c0 ``Nat.le_of_ble_eq_true) (lit a) (lit b) rflB
    let pf ← apN ``W.runP [(`c, cE), (`K, lit 112), (`sg, C "sg"), (`φ, phi), (`w, lit 80), (`lam, lit 6), (`n, n), (`V, C "L8"), (`B, e7 s!"{X}_BM"), (`B', e7 s!"{X}z_BM"),
      (`E, lit E), (`E', lit E'), (`T, e7 (top ++ "T")), (`q, q), (`x, lit x), (`fl, flE), (`e, e), (`v, lit val), (`X, lit X0)]
      [.bvar 0, e7 s!"{X}_eqZ", e7 (top ++ "_ok"), ble (x + 1) 8, e7 (nam ++ "_fl"), f7, ble X0 X0]
    let ty := mkApp4 (c0 ``W.RunQ) q flE (mkApp (c0 ``Hv) (mkApp3 (c0 ``hF) phi cE (lit 112))) (lit X0)
    addT (c7 (nam ++ "_x")) (.forallE `M (C "OK") ty .default) (.lam `M (C "OK") pf .default)
    return X0
  let psi := mkAppN (c0 ``W.fD) #[lit sh.F, lit sh.R, lit sh.df, lit sh.dr]
  addT (c7 (nam ++ "_fl")) (isTrue (mkApp4 (c0 ``W.flB) psi (lit sh.F) (lit sh.df) flE)) rflB
  let C := fun (s : String) => c0 (`Chess.C7 ++ Name.mkSimple X ++ Name.mkSimple s)
  let phi := φ.e g td
  let cE := c0 (cfg X).c
  let n := lit (depth m.top.size)
  let ble := fun (a b : Nat) => mkApp3 (c0 ``Nat.le_of_ble_eq_true) (lit a) (lit b) rflB
  let pf ← apN ``W.Mach7.run [(`c, cE), (`K, lit 112), (`sg, C "sg"), (`φ, phi), (`w, lit 80), (`lam, lit 6), (`n, n), (`V, C "L8"), (`B, e7 s!"{X}_BM"), (`B', e7 s!"{X}f_BM"), (`ψ, psi),
    (`E, lit E), (`E', lit E'), (`T, e7 (top ++ "T")), (`F, lit sh.F), (`D, lit sh.df), (`fl, flE), (`e, e), (`v, lit val), (`X, lit X0)]
    [.bvar 0, C "eq7", e7 (top ++ "_ok"), ble (sh.F + 1) 8, ble (sh.df + 1) 8, e7 (nam ++ "_fl"), f7, ble X0 X0]
  let hv := mkApp (c0 ``Hv) (mkApp3 (c0 ``hF) phi cE (lit 112))
  let ty := mkAppN (c0 ``W.RunK) #[lit sh.F, lit sh.R, lit sh.df, lit sh.dr, lit 4, sh.val, sh.E, lit sh.K, hv, lit X0]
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
  let mut hf := mkApp4 (c0 ``W.FEqB.zero) fl0 flE (bmE X fl0) (bmE X flE)
  for k in List.range (8 - b) do
    let d := 7 - k
    addFile s!"{nam}_E{d}" v0.nmF flE d
    hf := mkAppN (c0 ``W.FEqB.succ) #[lit k, fl0, flE, bmE X fl0, bmE X flE, e7 s!"{v0.nmF}_f{d}", hf, e7 s!"{v0.nmF}_F{d}", e7 s!"{nam}_E{d}",
      rfE (.forallE `t natT (.forallE `τ natT lt2T .default) .default) (.app (bmE X flE) (lit d))]
  let h := mkAppN (c0 ``W.VecS.congrW) #[c0 ``Pb7, lit c, lnE v0.L, mkApp2 (c0 ``VB) (lit (depth c)) (qsE (depth c) v0.Qs), bmE X fl0, bmE X flE, topE, fl0, flE, lit v0.k, v0.e, v0.h, hf]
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

/-! ## The runs -/

def machW (td : Nat) : String := (if td < 3 then "E" else "I") ++ "3"

/-- Values at the end of the machines with marks of both colors. -/
def addTopW (X : String) (g td : Nat) : CommandElabM Unit := Chess.R7.Gen.addTopL X s!"wtop{X}{g}{td}" phX g td

/-- Good shapes, `D`'s king at `df dr`, exact classes. -/
def famW (X : String) (DK F R td : Nat) : Fam :=
  { X, top := s!"wtop{X}{grp6 (ktyp F R)}{td}", nm := s!"W{F}{R}", far := DK + 1, ph := phX, lim := 12
    rx := fun df dr => { F, R, df, dr, val := nmE' ``val0 [td], E := nmE' ``cellEN [DK, df, dr, td], W := lit 0, K := 1000 }
    fl := fun df dr => W.fileK (val0 td) (cellEN DK df dr td) 1000 DK F R df dr
    flE := fun df dr => mkAppN (c0 ``W.fileK) #[nmE' ``val0 [td], nmE' ``cellEN [DK, df, dr, td], lit 1000, lit DK, lit F, lit R, lit df, lit dr]
    af := fun df dr d => oneBk (W.fileK (val0 td) (cellEN DK df dr td) 1000 DK F R df dr d) (demS DK df dr d) }

/-- Bound in the type of a run. -/
def valX (n : Name) : CommandElabM (Nat × Expr) := do
  let some ci := (← getEnv).find? n | throwError "run {n}"
  let .forallE _ _ t _ := ci.type | throwError "type of {n}"
  let e := t.appArg!
  let some v := e.rawNatLit? <|> e.nat? | throwError "number in {n}"
  return (v, t)

/-- `w1_F R_df dr : Tab1 → OK → OK → CardLE (PosA (AK ..) ...) v` with the surplus and the old term of `s1_F R_df dr`. -/
def addW1 (X : String) (DK F R td df dr : Nat) (sh : Array (Option Vb)) : CommandElabM Nat := do
  let φ := famW X DK F R td
  let g := grp6 (ktyp F R)
  let x ← famPair φ g td df dr sh
  let eb := EwB F R df dr eB; let e0 := PP (eK7 (cellEN DK df dr td) F R df dr)
  let (p, q) := pqX
  let sq := s!"{F}{R}_{df}{dr}"
  let (yT, _) ← valX (c7 s!"VC1{sq}_x"); let (yF, _) ← valX (c7 s!"VC0{sq}_x")
  let exU := (← getEnv).contains (c7 s!"VU{sq}_x")
  let nU := if exU then s!"VU{sq}_x" else s!"BU{sq}_x"
  let (u, tU) ← valX (c7 nU)
  let some zE := tU.find? (·.isAppOfArity ``valU 2) | throwError "no factor in {nU}"
  let some z := zE.appArg!.rawNatLit? <|> zE.appArg!.nat? | throwError "factor in {nU}"
  let den := 2 ^ 25 * 2 ^ 112 * p * z * e0 * eb
  let v := cdiv (32 * p * z * eb * x + 32 * q * z * e0 * yT + 32 * q * z * e0 * yF + 6 * p * e0 * u) den
  let C := cfg X
  let ok := fun (X : String) => c0 (`Chess.C7 ++ Name.mkSimple X ++ `OK)
  let nam := s!"w1_{sq}"
  let T := mkAppN (c0 ``Tab1) #[lit C.lo, lit C.hi, c0 ``fX, c0 ``fXB, c0 C.c]
  let tb ← apN ``Tab1.at [(`lo, lit C.lo), (`hi, lit C.hi), (`L, c0 ``fX), (`LB, c0 ``fXB), (`c, c0 C.c), (`tm, lit (ktyp F R)), (`td, lit td)] [.bvar 2, rflB]
  let H := fun (φ : Ph) => mkApp (c0 ``Hv) (mkApp3 (c0 ``hF) (φ.e g td) (c0 C.c) (lit 112))
  let A := mkAppN (c0 ``W.AK) #[lit F, lit R, lit df, lit dr]
  let base := fun (K X : Nat) (φ : Ph) => [(`DK, lit DK), (`F, lit F), (`R, lit R), (`df, lit df), (`dr, lit dr), (`K, lit K), (`H, H φ), (`X, lit X)]
  let r0 ← apN ``W.RunK.rba ((`val, nmE' ``val0 [td]) :: (`E, nmE' ``cellEN [DK, df, dr, td]) :: base 1000 x phX) [.app (e7 s!"{φ.nm}_{df}{dr}_x") (.bvar 1), nmE' ``val0_ok [td], rflB]
  let rB := fun (n : String) (v : Va) (ex : Bool) (X : Nat) (ph : Ph) => do
    let h := Expr.app (e7 n) (.bvar 0)
    let E := if ex then PP (eK7 (fun _ _ => eB) F R df dr) else eb
    let r ← if ex then apN ``RB.mkV ((`val, v.e) :: (`E, cstE eB) :: base v.K X ph) [v.ok, rflB, h]
      else apN ``RB.mk1 ((`val, v.e) :: (`e, lit eB) :: base v.K X ph) [v.ok, rflB, h]
    let _ := E
    let ty ← liftTermElabM (do let t ← inferType r; instantiateMVars t)
    let a := ty.getAppArgs
    apN ``W.RBA.of [(`A, A), (`DK, lit DK), (`F, lit F), (`R, lit R), (`df, lit df), (`dr, lit dr), (`val, v.e), (`K, lit v.K), (`E, a[7]!), (`H, a[8]!), (`X, lit X)] [r]
  let pf ← apN ``W.A1_pair [(`A, A), (`DK, lit DK), (`F, lit F), (`R, lit R), (`df, lit df), (`dr, lit dr), (`p, lit p), (`q, lit q), (`z, lit z), (`E0, lit e0), (`e, lit eB),
    (`K, lit 112), (`v, lit v), (`L, c0 ``fX), (`LB, c0 ``fXB), (`g, lit g), (`c, c0 C.c), (`X, lit x), (`YT, lit yT), (`YF, lit yF), (`U, lit u)]
    [tb, r0, ← rB s!"VC1{sq}_x" (vaC td p q true) true yT phXS, ← rB s!"VC0{sq}_x" (vaC td p q false) true yF phXS, ← rB nU (vaU td z) exU u phXB, rflB, rflB, rflB]
  let ty := mkApp3 (mkConst ``Chess.Count.CardLE [0]) (c0 ``Board) (mkAppN (c0 ``W.PosA) #[A, lit DK, lit F, lit R, lit df, lit dr]) (lit v)
  addT (c7 nam) (.forallE `T T (.forallE `M (ok X) (.forallE `M' (ok (machT td)) ty .default) .default) .default)
    (.lam `T T (.lam `M (ok X) (.lam `M' (ok (machT td)) pf .default) .default) .default)
  logT s!"{nam} {v} surplus {1000000 * q * e0 * (yT + yF) / (p * eb * x)} ppm; old term {1000000 * 6 * e0 * u / (32 * z * eb * x)} ppm" 0
  return v

/-- All squares of `D`'s king of the types `tds` for one square of `M`'s king. -/
def addSqW (X : Nat → String) (DK F R : Nat) (tds : List Nat) (only : List Nat := []) : CommandElabM Unit := do
  let t0 ← IO.monoMsNow
  let g := grp6 (ktyp F R)
  for td in tds do
    let kds := (List.range 32).filter fun i => ktyp (i / 8) (i % 8) == td && !adjK F R (i / 8) (i % 8) && (only.isEmpty || only.contains i)
    unless kds.isEmpty do
      let lo := kds.foldl (fun a i => min a (min 8 (i / 8 + DK + 1))) 8
      let sh ← famShared (famW (X td) DK F R td) g td lo
      for i in kds do
        discard <| addW1 (X td) DK F R td (i / 8) (i % 8) sh
        logT s!"  pair {F}{R} {i / 8}{i % 8} done" t0

/-! ## Pawn runs -/

def phP : Ph := .fac ``W.hBX W.hBX
def eBp : Nat := 16

/-- Values at the end for the pawn runs, and the tables without three to six pawns. -/
def addTopP (g td : Nat) : CommandElabM Unit := Chess.R7.Gen.addTopL (machP td) s!"ptop{g}{td}" phP g td

/-- Pawn on file `q`; `z = 0`: the values, exact classes, otherwise the old term, one state. For the shared files the pawn stands on no file (`q = 100`). -/
def famQ (DK F R td z q : Nat) : Fam :=
  let X := machP td
  let q' := fun (df : Nat) => if df == 100 then 100 else q
  let nm := (if z == 0 then "Q" else s!"QU{z}_") ++ (if q == 100 then "" else s!"{q}_") ++ s!"{F}{R}"
  if z == 0 then
    let fl := fun (df dr : Nat) => W.fileP W.valP (W.cellP DK df dr) 64 DK (q' df) F R df dr
    { X, top := s!"ptop{grp6 (ktyp F R)}{td}", nm, far := DK + 1, ph := phP, lim := 12
      rx := fun df dr => { F, R, df, dr, val := c0 ``W.valP, E := nmE' ``W.cellP [DK, df, dr], W := lit 0, K := 64 }
      fl, flE := fun df dr => mkAppN (c0 ``W.fileP) #[c0 ``W.valP, nmE' ``W.cellP [DK, df, dr], lit 64, lit DK, lit (q' df), lit F, lit R, lit df, lit dr]
      af := fun df dr d => oneBk (fl df dr d) (demS DK df dr d) }
  else
    let fl := fun (df dr : Nat) => W.fileP1 (W.valPU z) eBp (64 * z) DK (q' df) F R df dr
    { X, top := s!"ptop{grp6 (ktyp F R)}{td}", nm, far := DK + 1, ph := phP, lim := 3, keep := 6
      rx := fun df dr => { F, R, df, dr, val := nmE' ``W.valPU [z], E := lit eBp, W := lit 0, K := 64 * z }
      fl, flE := fun df dr => mkAppN (c0 ``W.fileP1) #[nmE' ``W.valPU [z], lit eBp, lit (64 * z), lit DK, lit (q' df), lit F, lit R, lit df, lit dr]
      af := fun df dr d => oneBk (fl df dr d) [0] }

/-- `p1_F R_df dr_q : Tab1P → OK → CardLE (PosA (AP q (dr - 1)) ...) v`. -/
def addP1 (DK F R td df dr q z : Nat) : CommandElabM Nat := do
  let g := grp6 (ktyp F R)
  let b := min 8 (df + DK + 1)
  let run := fun (z : Nat) => do
    famPair (famQ DK F R td z q) g td df dr ((Array.replicate 9 none).set! b (some (← topShared (famQ DK F R td z 100) g td b)))
  let x ← run 0
  let u ← run z
  let X := machP td
  let eb := EwB F R df dr eBp; let e0 := PP (eK7 (W.cellP DK df dr) F R df dr)
  let v := cdiv (16 * z * eb * x + 6 * e0 * u) (2 ^ 24 * 2 ^ 112 * z * e0 * eb)
  let C := cfg X
  let ok := c0 (`Chess.C7 ++ Name.mkSimple X ++ `OK)
  let nam := s!"p1_{F}{R}_{df}{dr}_{q}"
  let T := mkAppN (c0 ``W.Tab1P) #[lit C.lo, lit C.hi, c0 ``W.hBX, c0 C.c]
  let tb ← apN ``W.Tab1P.at [(`lo, lit C.lo), (`hi, lit C.hi), (`L, c0 ``W.hBX), (`c, c0 C.c), (`tm, lit (ktyp F R)), (`td, lit td)] [.bvar 1, rflB]
  let H := mkApp (c0 ``Hv) (mkApp3 (c0 ``hF) (phP.e g td) (c0 C.c) (lit 112))
  let base := [(`q, lit q), (`DK, lit DK), (`F, lit F), (`R, lit R), (`df, lit df), (`dr, lit dr)]
  let h0 ← apN ``W.RunQ.rba (base ++ [(`val, c0 ``W.valP), (`E, nmE' ``W.cellP [DK, df, dr]), (`K, lit 64), (`H, H), (`X, lit x)])
    [.app (e7 s!"{(famQ DK F R td 0 q).nm}_{df}{dr}_x") (.bvar 0), c0 ``W.valP_ok, rflB]
  let hU ← apN ``W.RunQ.rba1 (base ++ [(`val, nmE' ``W.valPU [z]), (`e, lit eBp), (`K, lit (64 * z)), (`H, H), (`X, lit u)])
    [.app (e7 s!"{(famQ DK F R td z q).nm}_{df}{dr}_x") (.bvar 0), nmE' ``W.valPU_ok [z], rflB]
  let pf ← apN ``W.P1_pair (base ++ [(`r0, lit (dr - 1)), (`z, lit z), (`E0, lit e0), (`e, lit eBp), (`K, lit 112), (`v, lit v), (`L, c0 ``W.hBX), (`g, lit g), (`c, c0 C.c),
    (`E, nmE' ``W.cellP [DK, df, dr]), (`X, lit x), (`U, lit u)]) [tb, h0, hU, rflB, rflB, rflB]
  let ty := mkApp3 (mkConst ``Chess.Count.CardLE [0]) (c0 ``Board) (mkAppN (c0 ``W.PosA) #[mkApp2 (c0 ``W.AP) (lit q) (lit (dr - 1)), lit DK, lit F, lit R, lit df, lit dr]) (lit v)
  addT (c7 nam) (.forallE `T T (.forallE `M ok ty .default) .default) (.lam `T T (.lam `M ok pf .default) .default)
  logT s!"{nam} {v} old term {1000000 * 6 * e0 * u / (16 * z * eb * x)} ppm, z {z}" 0
  return v

/-- Pawn runs for all squares of `D`'s king of the types `tds` for one square of `M`'s king. -/
def addSqQ (DK F R : Nat) (tds : List Nat) (only : List Nat := []) : CommandElabM Unit := do
  let t0 ← IO.monoMsNow
  for td in tds do
    for i in List.range 32 do
      let df := i / 8; let dr := i % 8
      if ktyp df dr == td && !adjK F R df dr && (only.isEmpty || only.contains i) then
        for q in [df - 1, df + 1] do
          if (q == df + 1 || df == q + 1) && W.fD F R df dr q && 3 ≤ dr then
            discard <| addP1 DK F R td df dr q 4
            logT s!"  pawn run {F}{R} {df}{dr} {q} done" t0

elab "r9_ptop " g:num t:num : command => addTopP g.getNat t.getNat
elab "r9_p1 " f:num r:num ts:num+ : command => addSqQ 4 f.getNat r.getNat (ts.toList.map (·.getNat))
elab "r9_p1_test " f:num r:num a:num b:num : command => addSqQ 4 f.getNat r.getNat [ktyp a.getNat b.getNat] [8 * a.getNat + b.getNat]
/-- The tables `Xz_*` without three to six pawns, and `X_eqZ`. -/
def addZ (X : String) : CommandElabM Unit := do
  let m ← m7 X
  let fn := m.fn.map fun f => f.map fun r => (Array.range 10).map fun τ => (if 3 ≤ τ && τ < 7 then default else r[τ]! : Lt2)
  Chess.R7.W.C.CGen.addTabs (X ++ "z") fn
  let ns := (Array.range 8).map fun d => lit (depth (cnt7 m d))
  for d in List.range 8 do addT (c7 s!"{X}_eqZ_{d}") (isTrue (mkApp4 (c0 ``W.eqZB) ns[d]! ns[d]! (e7 s!"{X}_Bt{d}") (e7 s!"{X}z_Bt{d}"))) rflB
  addT (c7 s!"{X}_eqZ") (mkApp2 (c0 ``W.EqZ) (e7 s!"{X}_BM") (e7 s!"{X}z_BM")) (mkAppN (c0 ``W.EqZ.of) (ns ++ ns ++ (Array.range 8).map (fun d => e7 s!"{X}_Bt{d}") ++
    (Array.range 8).map (fun d => e7 s!"{X}z_Bt{d}") ++ (Array.range 8).map fun d => e7 s!"{X}_eqZ_{d}"))
elab "r9_z " x:str : command => addZ x.getString

elab "r9_top " x:str g:num t:num : command => addTopW x.getString g.getNat t.getNat
elab "r9_s1 " f:num r:num ts:num+ : command => addSqW machW 4 f.getNat r.getNat (ts.toList.map (·.getNat))
elab "r9_s1_test " x:str f:num r:num a:num b:num : command => addSqW (fun _ => x.getString) 4 f.getNat r.getNat [ktyp a.getNat b.getNat] [8 * a.getNat + b.getNat]

end Chess.R7.Ep.WGen
