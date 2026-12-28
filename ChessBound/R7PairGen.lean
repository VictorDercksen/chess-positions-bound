import ChessBound.R7Gen
/-! # Programs that write the evaluation of pairs of kings, at most one checker -/

namespace Chess.R7.Gen
open Lean Elab Command Meta Chess Chess.Count Chess.R5 Chess.R6 Chess.R7 Chess.R5.Gen Chess.R6.Gen

def fileE7 (DK F R df dr td : Nat) : Expr := mkAppN (c0 ``fileS) #[lit DK, lit F, lit R, lit df, lit dr, lit td]
def frT : Expr := c0 ``Fr

/-- Vector with its proof `VecS m L (V8 Q) (HC7 B top fl k) e`. -/
structure Vc where
  Q : Expr
  h : Expr
  L : List Nat
  e : Expr
  en : Nat
  V : Array (Array Nat)
  k : Nat

def loOf (L : List Nat) : List (Option Nat) := (List.range 8).map fun j => if L.contains j then some j else none

/-- A step of file `d = 7 - k`; `num`: compute the numbers too. -/
def stepS (X nam : String) (flE topE : Expr) (fl : Nat → Fr) (L : List Nat) (v : Vc) (num := true) : CommandElabM Vc := do
  let m ← m7 X
  let d := 7 - v.k
  let f := fl d
  let s := Nat.log2 f.gr + 1
  let fN := s!"{nam}_f{d}"
  addE (c7 fN) frT (frE f)
  addT (c7 (fN ++ "_eq")) (eqE frT (.app flE (lit d)) (e7 fN)) (rfE frT (e7 fN))
  let gN := s!"{nam}_G{d}"
  addG gN f (e7 fN) s id idσ (loOf L)
  let n := depth (cnt7 m d); let n' := depth (cnt7 m (d+1))
  let Q := mkAppN (c0 ``nxt) #[lit n, lit n', e7 s!"{X}_A{d}", e7 s!"{X}_Z{d}", e7 gN, v.Q]
  let h ← apN ``T7.step [(`n, lit n), (`n', lit n'), (`B, e7 s!"{X}_BM"), (`sb, lit m.sb), (`m, lit (cnt7 m d)), (`m', lit (cnt7 m (d+1))),
    (`rows, e7 s!"{X}_Bt{d}"), (`StA, e7 s!"{X}_A{d}"), (`Z, e7 s!"{X}_Z{d}"), (`k, lit v.k), (`top, topE), (`fl, flE), (`f, e7 fN),
    (`L, lnE L), (`L', lnE v.L), (`Lo, listE optT ((loOf L).map optE)), (`s, lit s), (`e, v.e), (`G, e7 gN), (`Q, v.Q)]
    [e7 s!"{X}_T{d}", e7 (fN ++ "_eq"), v.h, e7 (gN ++ "_ok"), rflB, rflB, rflB]
  let V ← if num then stepN7 m d f L v.L s v.V else pure #[]
  return { Q, h, L, e := mulP v.e (m.sb + s), en := v.en * 2 ^ (m.sb + s), V, k := v.k + 1 }

def hcE (X : String) (topE flE : Expr) (k : Nat) : Expr := mkApp4 (c0 ``HC7) (e7 s!"{X}_BM") topE flE (lit k)

/-- Stores the vector (state 0 only) as a constant. -/
def store (X nam : String) (topE flE : Expr) (v : Vc) : CommandElabM Vc := do
  let m ← m7 X
  let d := 8 - v.k
  let c := cnt7 m d; let n := depth c
  let z := lit 0
  let lv := packLeaves (v.V.map fun x => x[0]!)
  let l3 := fun (i : Nat) => mk8E natT (#[lv[i]!] ++ Array.replicate 7 z)
  addE (c7 nam) (pT p3T n) (treeE p3T l3 (l3 0) c n 0 1)
  addT (c7 (nam ++ "_c")) (isTrue (mkApp3 (c0 ``Chess.R7.eq0) (lit n) v.Q (e7 nam))) rflB
  let H := hcE X topE flE v.k
  let pf ← apN ``VecS.eq0 [(`n, lit n), (`m, lit c), (`Q, v.Q), (`Q', e7 nam), (`H, H), (`e, v.e), (`e', lit v.en)] [v.h, e7 (nam ++ "_c"), rflB]
  addT (c7 (nam ++ "_ok")) (mkAppN (c0 ``VecS) #[lit c, lnE [0], mkApp2 (c0 ``V8) (lit n) (e7 nam), H, lit v.en]) pf
  return { v with Q := e7 nam, h := e7 (nam ++ "_ok"), e := lit v.en }

/-- Stores the vector with all states. -/
def store8 (X nam : String) (topE flE : Expr) (v : Vc) : CommandElabM Vc := do
  let m ← m7 X
  let d := 8 - v.k
  let c := cnt7 m d; let n := depth c
  let lv := packLeaves (v.V.flatMap fun x => (Array.range 8).map fun j => x[j]!)
  let l3 := fun (i : Nat) => mk8E natT ((Array.range 8).map fun j => lv[8 * i + j]!)
  addE (c7 nam) (pT p3T n) (treeE p3T l3 (l3 0) c n 0 1)
  addT (c7 (nam ++ "_c")) (isTrue (mkApp3 (c0 ``Chess.R7.eq8) (lit n) v.Q (e7 nam))) rflB
  let H := hcE X topE flE v.k
  let pf ← apN ``VecS.eq8 [(`n, lit n), (`m, lit c), (`L, lnE v.L), (`Q, v.Q), (`Q', e7 nam), (`H, H), (`e, v.e), (`e', lit v.en)] [v.h, e7 (nam ++ "_c"), rflB]
  addT (c7 (nam ++ "_ok")) (mkAppN (c0 ``VecS) #[lit c, lnE v.L, mkApp2 (c0 ``V8) (lit n) (e7 nam), H, lit v.en]) pf
  return { v with Q := e7 nam, h := e7 (nam ++ "_ok"), e := lit v.en }

def topVc (X : String) (g td : Nat) (flE : Expr) : CommandElabM Vc := do
  let m ← m7 X
  let c := m.top.size; let n := depth c
  let nm := s!"top{g}{td}"
  let h ← apN ``VecS.top [(`n, lit n), (`m, lit c), (`B, e7 s!"{X}_BM"), (`fl, flE), (`T, e7 (nm ++ "T")), (`Q, e7 (nm ++ "V"))] [e7 (nm ++ "_c")]
  return { Q := e7 (nm ++ "V"), h, L := [0], e := lit 1, en := 1, V := (topV m g td).map fun v => #[packV v] ++ Array.replicate 7 0, k := 0 }

def dsN7 (x : Nat) : Nat := (List.range 8).foldl (fun s i => s + (x >>> (200 * i)) % 2 ^ 200) 0

/-- Test: one pair, all files; the vectors before the files without lines of `D`'s king are stored. `bad = 1`: value too small by 1. -/
def addPairT (DK F R df dr bad : Nat) : CommandElabM Unit := do
  let t0 ← IO.monoMsNow
  let td := ktyp df dr; let g := grp6 (ktyp F R); let X := machOf td
  let flE := fileE7 DK F R df dr td
  let nam := s!"S{F}{R}_{df}{dr}"
  let topE := mkApp2 (c0 ``topG) (lit (depth (← m7 X).top.size)) (e7 s!"top{g}{td}T")
  let mut v ← topVc X g td flE
  let mut acc := 0
  for k in List.range 8 do
    let d := 7 - k
    let L := states DK df dr d
    v ← stepS X nam flE topE (fileS DK F R df dr td) L v
    logT s!"pair {F}{R} {df}{dr}, file {d}, states {L}" t0
    if d > df + DK then
      v ← store X s!"{nam}_V{d}" topE flE v
      logT s!"stored" t0
    acc := if d > df + DK then 0 else acc + L.length
    if d ≥ 2 && (acc ≥ 12 || acc ≥ 8 && d == df) then
      acc := 0
      v ← store8 X s!"{nam}_V{d}" topE flE v
      logT s!"stored" t0
  let j := v.L.headD 0
  let val := dsN7 v.V[0]![j]! - (if bad == 1 then 1 else 0)
  let c := cnt7 (← m7 X) 0
  let x := mkApp (c0 ``dsum7) (mkApp4 (c0 ``V8) (lit (depth c)) v.Q (lit j) (lit 0))
  addT (c7 (nam ++ "_v")) (isTrue (mkApp2 (c0 ``Nat.beq) x (lit val))) rflB
  logT s!"pair {F}{R} {df}{dr}, value {val}, factor 2^{Nat.log2 v.en}, checked" t0

end Chess.R7.Gen
