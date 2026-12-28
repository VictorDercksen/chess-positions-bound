import ChessBound.R7PatGen
import ChessBound.R7Pairs
/-!
# Programs that write the pairs of kings

Every run (shapes with at most one checker, patterns of two checkers, bad shapes) is a family `Fam` of files; the vectors of the files that do not depend
on the square of `D`'s king are shared. Results: `s1_F R_df dr`, `s2_F R_df dr`, bounds for the numbers of boards from the table and the certificate.
Nothing here is trusted.
-/

namespace Chess.R7.Gen
open Lean Elab Command Meta Chess Chess.Count Chess.R5 Chess.R6 Chess.R7 Chess.R5.Gen Chess.R6.Gen

/-- `far`: files from `df + far` on do not depend on the square of `D`'s king, they are those of the square `100 0`. `stAll`: number of evaluations
after which a vector is stored. -/
structure Fam where
  X : String
  top : String
  nm : String
  two : Bool
  fl : Nat → Nat → Nat → Fr
  flE : Nat → Nat → Expr
  far : Nat
  af : Nat → Nat → Nat → AF
  lim : Nat

def Fam.topE (φ : Fam) : CommandElabM Expr := return mkApp2 (c0 ``topG) (lit (depth (← m7 φ.X).top.size)) (e7 (φ.top ++ "T"))

/-- Vector at the end. -/
def topVcF (φ : Fam) (g td : Nat) (flE : Expr) : CommandElabM Vb := do
  let m ← m7 φ.X
  let c := m.top.size; let n := depth c
  let h0 ← apN ``VecS.top [(`n, lit n), (`m, lit c), (`B, e7 s!"{φ.X}_BM"), (`fl, flE), (`T, e7 (φ.top ++ "T")), (`Q, e7 (φ.top ++ "V"))] [e7 (φ.top ++ "_c")]
  let h1 ← apN ``VecS.toB [(`n, lit n), (`m, lit c), (`e, lit 1), (`Q, e7 (φ.top ++ "V")), (`H, hcE φ.X (← φ.topE) flE 0)] [h0]
  let V0 := (topV m g td φ.two).map fun v => #[packV v] ++ Array.replicate 7 0
  return Vb.mk [e7 (φ.top ++ "V")] h1 [0] (lit 1) 1 V0 0 0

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
    v ← storeB φ.X s!"{nam}_V{d}" topE flE v
    out := out.set! d (some v)
  return out

/-- The result of a run: `nam_x : OK → S (range 8) VF7 ≤ X`, returns `X`. -/
def finRun (X top nam : String) (F g td : Nat) (mk : Bool) (topE flE Vx x : Expr) (p : Expr) (L : List Nat) (h e : Expr) (en val : Nat) : CommandElabM Nat := do
  let m ← m7 X
  let j := L.headD 0
  let c := cnt7 m 0
  tim 4 <| addT (c7 (nam ++ "_v")) (isTrue (mkApp2 (c0 ``Nat.beq) x (lit val))) rflB
  let f7 ← apN ``VecS.fin [(`p, p), (`m, lit c), (`L, lnE L), (`V, Vx), (`H, hcE X topE flE 8), (`e, e), (`v, lit val), (`j, lit j)]
    [h, mkApp3 (c0 ``Nat.le_of_ble_eq_true) (lit 1) (lit c) rflB, mkApp3 (mkConst ``List.Mem.head [0]) natT (lit j) (lnE (L.drop 1)),
      mkApp3 (c0 ``Nat.eq_of_beq_eq_true) x (lit val) (e7 (nam ++ "_v"))]
  let E := 2 ^ (7 * m.sb + m.ua); let E' := 2 ^ m.f1
  let X0 := E' * 64 * (en * val) / E
  addT (c7 (nam ++ "_fl")) (isTrue (mkApp2 (c0 ``flB) (lit F) flE)) rflB
  let C := fun (s : String) => c0 (`Chess.C7 ++ Name.mkSimple X ++ Name.mkSimple s)
  let phi := mkApp3 (c0 ``facL) (c0 (if mk then ``mT6 else ``fT6)) (lit g) (lit td)
  let cE := mkApp (c0 ``_root_.Chess.R6.c6) (lit (if td < 3 then 0 else 3))
  let n := lit (depth m.top.size)
  let ble := fun (a b : Nat) => mkApp3 (c0 ``Nat.le_of_ble_eq_true) (lit a) (lit b) rflB
  let pf ← apN ``Mach7.run [(`c, cE), (`K, lit 112), (`sg, C "sg"), (`φ, phi), (`w, lit 80), (`lam, lit 6), (`n, n), (`V, C "L8"), (`B, e7 s!"{X}_BM"),
    (`E, lit E), (`E', lit E'), (`T, e7 (top ++ "T")), (`F, lit F), (`fl, flE), (`e, e), (`v, lit val), (`X, lit X0)]
    [.bvar 0, e7 (top ++ "_ok"), ble (F + 1) 8, e7 (nam ++ "_fl"), f7, ble X0 X0]
  let hv := mkApp2 (c0 ``Hv) (mkApp3 (c0 ``hF) phi cE (lit 112))
  let ty := mkApp4 (mkConst ``LE.le [0]) natT (c0 ``instLENat)
    (mkApp3 (mkConst ``Chess.Count.S [0]) natT (mkApp (c0 ``List.range) (lit 8)) (natLam `s (mkAppN (c0 ``VF7) #[.app (c0 ``Hv) (mkApp3 (c0 ``hF) phi cE (lit 112)), flE, lit 8,
      mkApp4 (c0 ``PS.mk) (lit 0) (lit 0) (lit 0) (lit 0), lit 0, .bvar 0]))) (lit X0)
  let _ := hv
  addT (c7 (nam ++ "_x")) (.forallE `M (C "OK") ty .default) (.lam `M (C "OK") pf .default)
  return X0

/-- One pair of a family, from the shared vectors. -/
def famPair (φ : Fam) (F g td df dr : Nat) (sh : Array (Option Vb)) : CommandElabM Nat := do
  let X := φ.X
  let m ← m7 X
  let flE := φ.flE df dr
  let nam := s!"{φ.nm}_{df}{dr}"
  let topE ← φ.topE
  let b := min 8 (df + φ.far)
  let some v0 := sh[b]! | throwError "no shared vector"
  let c := cnt7 m b
  let h ← apN ``VecS.congrB [(`p, c0 ``Pb7), (`m, lit c), (`L, lnE v0.L), (`V, mkApp2 (c0 ``VB) (lit (depth c)) (qsE (depth c) v0.Qs)), (`B, e7 s!"{X}_BM"), (`top, topE),
    (`fl, φ.flE 100 0), (`fl', flE), (`k, lit v0.k), (`e, v0.e)] [v0.h, rflB]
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
      v ← storeB X s!"{nam}_V{d}" topE flE v
    logT s!"{nam} file {d}, evaluations {n}{if low then ", stored" else ""}" 0
  logT s!"{nam}: ms for numbers, packing, functions, tables, checks {← tmRef.get}" 0
  tmRef.set (Array.replicate 6 0)
  let j := v.L.headD 0
  let val := dsN7 v.V[0]![j]!
  let c := cnt7 m 0
  let Vx := mkApp2 (c0 ``VB) (lit (depth c)) (qsE (depth c) v.Qs)
  let x := mkApp (c0 ``dsum7) (mkApp4 (c0 ``VB) (lit (depth c)) (qsE (depth c) v.Qs) (lit j) (lit 0))
  finRun X φ.top nam F g td φ.two topE flE Vx x (mkApp2 (c0 ``Nat.add) (c0 ``Pb7) (lit v.δ)) v.L v.h v.e v.en val

/-- The states of a file as one block, without combinations. -/
def oneBk (f : Fr) (L : List Nat) : AF :=
  -- inner states, closed under the cells
  let T0 := (L.flatMap fun j => f.inn.getD j []).eraseDups
  let T := f.cs.foldl (fun T c => (T ++ T.flatMap fun s => (c.tm s).map Tm.j).eraseDups) T0
  let T := f.cs.foldl (fun T c => (T ++ T.flatMap fun s => (c.tm s).map Tm.j).eraseDups) T
  let src := (T.filterMap fun s => f.out.getD s none).eraseDups
  { A := { cd := L.map fun _ => [], inn := f.inn, out := f.out, mx := [] }
    bs := #[{ Lo := (List.range 8).map fun j => if L.contains j then some j else none, T, src }] }

/-- The runs of `S1`: `D`'s king at `df dr`. -/
def famS (DK F R td : Nat) : Fam :=
  { X := machOf td, top := s!"top{grp6 (ktyp F R)}{td}", nm := s!"S{F}{R}", far := DK + 1
    fl := fun df dr => fileS DK F R df dr td
    flE := fun df dr => fileE7 DK F R df dr td
    two := false, lim := 12
    af := fun df dr d => oneBk (fileS DK F R df dr td d) (states DK df dr d) }

/-- Bad shapes for `S1`: size of the weights, factor. -/
def eB : Nat := 16
def zB : Nat := 2
def famB (DK F R td : Nat) : Fam :=
  { X := machOf td, top := s!"top{grp6 (ktyp F R)}{td}", nm := s!"B{F}{R}", far := DK + 1
    fl := fun df dr => fileB DK F R df dr td eB zB
    flE := fun df dr => mkAppN (c0 ``fileB) #[lit DK, lit F, lit R, lit df, lit dr, lit td, lit eB, lit zB]
    two := false, lim := 2
    af := fun df dr d => oneBk (fileB DK F R df dr td eB zB d) [0] }

def cdiv (a b : Nat) : Nat := (a + b - 1) / b

/-- `s1_F R_df dr : TableS1I → OK → CardLE (PosS ...) v`. -/
def addS1 (DK F R td df dr : Nat) (sh shB : Array (Option Vb)) : CommandElabM Nat := do
  let φ := famS DK F R td; let ψ := famB DK F R td
  let g := grp6 (ktyp F R)
  let x ← famPair φ F g td df dr sh
  let y ← famPair ψ F g td df dr shB
  let eb := EwB F R df dr eB; let es := EwS DK F R df dr td
  let den := 2 ^ 25 * 2 ^ 112 * zB * es * eb
  let v := cdiv (32 * zB * eb * x + 6 * es * y) den
  let ok := c0 (`Chess.C7 ++ Name.mkSimple φ.X ++ `OK)
  let nam := s!"s1_{F}{R}_{df}{dr}"
  let phi := mkApp3 (c0 ``facL) (c0 ``fT6) (lit g) (lit td)
  let cE := mkApp (c0 ``_root_.Chess.R6.c6) (lit 3)
  let tb ← apN ``tab1I [(`tm, lit (ktyp F R)), (`td, lit td)] [.bvar 1, rflB]
  let pf ← apN ``S1_pair [(`DK, lit DK), (`F, lit F), (`R, lit R), (`df, lit df), (`dr, lit dr), (`e, lit eB), (`z, lit zB), (`c, cE), (`K, lit 112), (`φ, phi),
    (`X, lit x), (`Y, lit y), (`v, lit v)] [tb, .app (e7 s!"{φ.nm}_{df}{dr}_x") (.bvar 0), .app (e7 s!"{ψ.nm}_{df}{dr}_x") (.bvar 0), rflB, rflB]
  let ty := mkApp3 (mkConst ``Chess.Count.CardLE [0]) (c0 ``Board) (mkAppN (c0 ``PosS) #[lit DK, lit F, lit R, lit df, lit dr]) (lit v)
  addT (c7 nam) (.forallE `T (c0 ``TableS1I) (.forallE `M ok ty .default) .default) (.lam `T (c0 ``TableS1I) (.lam `M ok pf .default) .default)
  logT s!"{nam} {v} bad {6 * es * y / (den / 10 ^ 6)} of {32 * zB * eb * x / (den / 10 ^ 6)} ppm units" (← IO.monoMsNow)
  return v

/-- All squares of `D`'s king of the types `tds` for one square of `M`'s king. -/
def addSqS (DK F R : Nat) (tds : List Nat) (only : List Nat := []) : CommandElabM Unit := do
  let t0 ← IO.monoMsNow
  let g := grp6 (ktyp F R)
  for td in tds do
    let kds := (List.range 32).filter fun i => ktyp (i / 8) (i % 8) == td && !adjK F R (i / 8) (i % 8) && (only.isEmpty || only.contains i)
    unless kds.isEmpty do
      let lo := kds.foldl (fun a i => min a (min 8 (i / 8 + DK + 1))) 8
      let sh ← famShared (famS DK F R td) g td lo
      let shB ← famShared (famB DK F R td) g td lo
      logT s!"shared {td}" t0
      for i in kds do
        discard <| addS1 DK F R td (i / 8) (i % 8) sh shB
        logT s!"  pair {F}{R} {i / 8}{i % 8} done" t0

/-! ## Two checkers -/

def zB2 : List Nat := [4, 6]
def auC (df dr : Nat) : Expr := e7 s!"Au{df}{dr}"
/-- The automaton as a function of the file. -/
def auF (df dr : Nat) : Expr := natLam `d (mkApp4 (mkConst ``List.getD [0]) (c0 ``Au) (auC df dr) (.bvar 0) (c0 ``Chess.R7.instInhabitedAu.default))

/-- The automaton of a square of `D`'s king with the check that it covers all patterns, and the sum of the factors. -/
def addAu (DK df dr : Nat) : CommandElabM Unit := do
  discard <| addAuto DK df dr
  addT (c7 s!"Au{df}{dr}_ok") (mkApp4 (c0 ``AuOK) (lit DK) (lit df) (lit dr) (auF df dr)) rflB
  let ρ := S (Chess.DC.pats DK (qs df dr)) fun q => rT q.ty
  let l := mkApp3 (mkConst ``Chess.Count.S [0]) (c0 ``Chess.DC.Pat) (mkApp2 (c0 ``Chess.DC.pats) (lit DK) (mkApp2 (c0 ``qs) (lit df) (lit dr)))
    (.lam `q (c0 ``Chess.DC.Pat) (mkApp (c0 ``rT) (mkApp (c0 ``Chess.DC.Pat.ty) (.bvar 0))) .default)
  addT (c7 s!"Au{df}{dr}_rho") (mkApp4 (mkConst ``LE.le [0]) natT (c0 ``instLENat) l (lit ρ)) (mkApp3 (c0 ``Nat.le_of_ble_eq_true) l (lit ρ) rflB)

def famP (DK F R td df dr : Nat) (au : Array AF) : Fam :=
  let _ := DK
  { X := machP td, top := s!"mtop{grp6 (ktyp F R)}{td}", nm := s!"P{F}{R}", far := 8
    fl := fun a b f => fileP F R a b f au[f]!.A
    flE := fun a b => .lam `d natT (mkAppN (c0 ``fileP) #[lit F, lit R, lit a, lit b, .bvar 0, (Expr.app (auF df dr) (.bvar 0)).headBeta]) .default
    two := true, lim := 12
    af := fun _ _ f => au[f]! }

def famB2 (F R td z : Nat) : Fam :=
  { X := machP td, top := s!"mtop{grp6 (ktyp F R)}{td}", nm := s!"D{F}{R}", far := 3
    fl := fun df dr => fileB2 F R df dr eB z
    flE := fun df dr => mkAppN (c0 ``fileB2) #[lit F, lit R, lit df, lit dr, lit eB, lit z]
    two := true, lim := 2
    af := fun df dr d => oneBk (fileB2 F R df dr eB z d) [0] }

/-- Value of a family without the kernel, one state: number and exponent. -/
def runNum (φ : Fam) (g td df dr : Nat) : CommandElabM (Nat × Nat) := do
  let m ← m7 φ.X
  let mut V := (topV m g td φ.two).map fun v => #[packV v]
  let mut e := 0
  for k in List.range 8 do
    let f := φ.fl df dr (7 - k)
    let W ← stepNB m (7 - k) f [0] V 1
    let s := min (Nat.log2 f.gr + 1) (maxBits W - 128)
    V := rndA s W
    e := e + m.sb + s
  return (dsN7 V[0]![0]!, e)

/-- `s2_F R_df dr : TableS2I → OK → CardLE (PosP ...) v`. -/
def addS2 (DK F R td df dr : Nat) (z : Nat) (shB : Array (Option Vb)) : CommandElabM Nat := do
  let au := bestAuto DK df dr
  let φ := famP DK F R td df dr au; let ψ := famB2 F R td z
  let g := grp6 (ktyp F R)
  let sh := (Array.replicate 9 none).set! 8 (some (← topVcF φ g td (φ.flE 100 0)))
  let x ← famPair φ F g td df dr sh
  let y ← famPair ψ F g td df dr shB
  let ρ := S (Chess.DC.pats DK (qs df dr)) fun q => rT q.ty
  let eb := EwB F R df dr eB; let ep := EwP F R df dr
  let den := 1600 * 2 ^ 20 * 2 ^ 112 * z * ep * eb
  let v := cdiv (16 * z * eb * x + 6 * z ^ 2 * ep * (ρ * y)) den
  let ok := c0 (`Chess.C7 ++ Name.mkSimple φ.X ++ `OK)
  let nam := s!"s2_{F}{R}_{df}{dr}"
  let phi := mkApp3 (c0 ``facL) (c0 ``mT6) (lit g) (lit td)
  let cE := mkApp (c0 ``_root_.Chess.R6.c6) (lit 3)
  let tb ← apN ``tab2I [(`tm, lit (ktyp F R)), (`td, lit td)] [.bvar 1, rflB]
  let pf ← apN ``S2_pair [(`DK, lit DK), (`F, lit F), (`R, lit R), (`df, lit df), (`dr, lit dr), (`e, lit eB), (`z, lit z), (`c, cE), (`K, lit 112), (`φ, phi),
    (`au, auF df dr), (`X, lit x), (`Y, lit y), (`ρ, lit ρ), (`v, lit v)]
    [tb, e7 s!"Au{df}{dr}_ok", .app (e7 s!"{φ.nm}_{df}{dr}_x") (.bvar 0), .app (e7 s!"{ψ.nm}_{df}{dr}_x") (.bvar 0), e7 s!"Au{df}{dr}_rho", rflB, rflB]
  let ty := mkApp3 (mkConst ``Chess.Count.CardLE [0]) (c0 ``Board) (mkAppN (c0 ``PosP) #[lit DK, lit F, lit R, lit df, lit dr]) (lit v)
  addT (c7 nam) (.forallE `T (c0 ``TableS2I) (.forallE `M ok ty .default) .default) (.lam `T (c0 ``TableS2I) (.lam `M ok pf .default) .default)
  logT s!"{nam} {v} bad per mille {1000 * 6 * z ^ 2 * ep * (ρ * y) / (16 * z * eb * x)}, z {z}" 0
  return v

/-- Squares of `D`'s king (`8 df + dr`) of one type for one square of `M`'s king, two checkers. -/
def addSqP (DK F R : Nat) (kds : List Nat) : CommandElabM Unit := do
  let g := grp6 (ktyp F R)
  let some i0 := kds.head? | return
  let td := ktyp (i0 / 8) (i0 % 8)
  -- the best factor for the bad shapes, by the first square
  let mut best := (0, 0)
  for z in zB2 do
    let (y, e) ← runNum (famB2 F R td z) g td (i0 / 8) (i0 % 8)
    let v := z * y * 2 ^ e
    if best.1 == 0 || v < best.2 then best := (z, v)
  let z := best.1
  let lo := kds.foldl (fun a i => min a (min 8 (i / 8 + 3))) 8
  let shB ← famShared (famB2 F R td z) g td lo
  for i in kds do
    if ktyp (i / 8) (i % 8) != td then throwError "types"
    unless adjK F R (i / 8) (i % 8) do discard <| addS2 DK F R td (i / 8) (i % 8) z shB

elab "r7_s1 " f:num r:num : command => addSqS 4 f.getNat r.getNat [3, 4, 5]
/-- Only one pair, for tests. -/
elab "r7_s1_test " f:num r:num a:num b:num : command => addSqS 4 f.getNat r.getNat [ktyp a.getNat b.getNat] [8 * a.getNat + b.getNat]
elab "r7_au " a:num b:num : command => addAu 4 a.getNat b.getNat
elab "r7_s2 " f:num r:num ks:num+ : command => addSqP 4 f.getNat r.getNat (ks.toList.map (·.getNat))

end Chess.R7.Gen
