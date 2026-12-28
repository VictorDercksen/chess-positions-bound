import ChessBound.R7PatGen
import ChessBound.R7Pairs
import ChessBound.R7PatN
import ChessBound.R7PairB
import ChessBound.R7Feq
import ChessBound.R7Castle
import ChessBound.R7Asm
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
  let V0 := (topL m φ.ph g td).map fun v => #[packV v] ++ Array.replicate 7 0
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

/-- The result of a run: `nam_x : OK → S (range 8) VF7 ≤ X`, returns `X`. -/
def finRun (X top nam : String) (F g td : Nat) (φ : Ph) (topE flE Vx x : Expr) (p : Expr) (L : List Nat) (h e : Expr) (en val : Nat) : CommandElabM Nat := do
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
  let phi := φ.e g td
  let cE := c0 (cfg X).c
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
  finRun X φ.top nam F g td φ.ph topE flE Vx x (mkApp2 (c0 ``Nat.add) (c0 ``Pb7) (lit v.δ)) v.L v.h v.e v.en val

/-- The states of a file as one block, without combinations. -/
def oneBk (f : Fr) (L : List Nat) : AF :=
  -- inner states, closed under the cells
  let T0 := (L.flatMap fun j => f.inn.getD j []).eraseDups
  let T := f.cs.foldl (fun T c => (T ++ T.flatMap fun s => (c.tm s).map Tm.j).eraseDups) T0
  let T := f.cs.foldl (fun T c => (T ++ T.flatMap fun s => (c.tm s).map Tm.j).eraseDups) T
  let src := (T.filterMap fun s => f.out.getD s none).eraseDups
  { A := { cd := L.map fun _ => [], inn := f.inn, out := f.out, mx := [] }
    bs := #[{ Lo := (List.range 8).map fun j => if L.contains j then some j else none, T, src }] }

/-- The states before file `d` that are needed. -/
def demS (DK df dr d : Nat) : List Nat := if d == df + 1 then [liveL DK df dr d] else states DK df dr d

/-- Applied constant with numbers. -/
def nmE' (f : Name) (l : List Nat) : Expr := mkAppN (c0 f) (l.map lit).toArray
def eB : Nat := 16
def cstE (e : Nat) : Expr := .lam `f natT (.lam `r natT (lit e) .default) .default

/-- Good shapes for `S1`: `D`'s king at `df dr`, exact classes. -/
def famS (DK F R td : Nat) : Fam :=
  { X := machOf td, top := s!"top{grp6 (ktyp F R)}{td}", nm := s!"S{F}{R}", far := DK + 1
    fl := fun df dr => fileG (val0 td) (cellEN DK df dr td) 1000 DK F R df dr
    flE := fun df dr => mkAppN (c0 ``fileG) #[nmE' ``val0 [td], nmE' ``cellEN [DK, df, dr, td], lit 1000, lit DK, lit F, lit R, lit df, lit dr]
    ph := phX, lim := 12
    af := fun df dr d => oneBk (fileG (val0 td) (cellEN DK df dr td) 1000 DK F R df dr d) (demS DK df dr d) }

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

/-- Bad shapes for `S1`, smallest machine. `ex`: with the exact classes at `D`'s king. -/
def famB (DK F R td : Nat) (v : Va) (sur ex : Bool) : Fam :=
  let fl := fun (df dr : Nat) => if ex then fileG v.val (fun _ _ => eB) v.K DK F R df dr else fileG1 v.val eB v.K DK F R df dr
  { X := machT td, top := (if sur then "s" else "b") ++ s!"top{grp6 (ktyp F R)}{td}", nm := s!"{if ex then "V" else "B"}{v.nm}{F}{R}", far := DK + 1
    fl := fl
    flE := fun df dr => mkAppN (c0 (if ex then ``fileG else ``fileG1)) #[v.e, if ex then cstE eB else lit eB, lit v.K, lit DK, lit F, lit R, lit df, lit dr]
    ph := if sur then phXS else phXB, keep := 6, lim := if ex then 16 else 3
    af := fun df dr d => oneBk (fl df dr d) (if ex then demS DK df dr d else [0]) }

def cdiv (a b : Nat) : Nat := (a + b - 1) / b

/-- Value of a family without the kernel, one state: number and exponent. -/
def runNum (φ : Fam) (g td df dr : Nat) : CommandElabM (Nat × Nat) := do
  let m ← m7 φ.X
  let mut V := (topL m φ.ph g td).map fun v => #[packV v]
  let mut e := 0
  for k in List.range 8 do
    let f := φ.fl df dr (7 - k)
    let W ← stepNB m (7 - k) f [0] V 1
    let s := min (Nat.log2 f.gr + 1) (maxBits W - 128)
    V := rndA s W
    e := e + m.sb + s
  return (dsN7 V[0]![0]!, e)

/-- The best factor for the bad shapes; `w z` is the weight of the value. -/
def bestZ (zs : List Nat) (fam : Nat → Fam) (w : Nat → Nat × Nat) (g td df dr : Nat) : CommandElabM Nat := do
  let mut best : Nat × Nat × Nat := (0, 0, 1)
  for z in zs do
    let (y, e) ← runNum (fam z) g td df dr
    let (p, q) := w z
    let n := y * 2 ^ e * p
    if best.1 == 0 || n * best.2.2 < best.2.1 * q then best := (z, n, q)
  return best.1

/-- Share of the old term in ppm above which the exact classes are used. -/
def thB : Nat := 200
/-- Weights `p / q` for the colors. -/
def pqX : Nat × Nat := (4, 1)
def zU : List Nat := [3, 4, 6]

/-- The shared vector for a bad run and the run. -/
def runBad (ψ : Fam) (F g td df dr DK : Nat) (key : String) : CommandElabM Nat := do
  let b := min 8 (df + DK + 1)
  famPair ψ F g td df dr ((Array.replicate 9 none).set! b (some (← topShared ψ g td b key)))

/-- `s1_F R_df dr : Tab1 → OK → OK → CardLE (PosS ...) v` (machine for the values, small machine for the bad shapes). -/
def addS1 (DK F R td df dr : Nat) (sh : Array (Option Vb)) : CommandElabM Nat := do
  let φ := famS DK F R td
  let g := grp6 (ktyp F R)
  let x ← famPair φ F g td df dr sh
  let eb := EwB F R df dr eB; let e0 := PP (eK7 (cellEN DK df dr td) F R df dr)
  let m ← m7 (machT td)
  let num := fun (ψ : Fam) => do
    let (y, e) ← runNum ψ g td df dr
    return 2 ^ m.f1 * 64 * (y * 2 ^ e) / 2 ^ (7 * m.sb + m.ua)
  -- one state or exact classes for the old term
  let mut bu : Nat × Nat := (0, 0)
  for z in zU do
    let r := 1000000 * 6 * e0 * (← num (famB DK F R td (vaU td z) false false)) / (32 * z * eb * x)
    if bu.1 == 0 || r < bu.2 then bu := (z, r)
  let (p, q) := pqX
  let ex := true
  let exU : Bool := decide (bu.2 > thB)
  let z := if exU then 4 else bu.1
  let ψ := fun (X : Bool) => famB DK F R td (vaC td p q X) true ex
  let ψU := famB DK F R td (vaU td z) false exU
  let yT ← runBad (ψ true) F g td df dr DK s!"p{p}q{q}"
  let yF ← runBad (ψ false) F g td df dr DK s!"p{p}q{q}"
  let u ← runBad ψU F g td df dr DK s!"z{z}"
  let den := 2 ^ 25 * 2 ^ 112 * p * z * e0 * eb
  let v := cdiv (32 * p * z * eb * x + 32 * q * z * e0 * yT + 32 * q * z * e0 * yF + 6 * p * e0 * u) den
  let C := cfg φ.X
  let ok := fun (X : String) => c0 (`Chess.C7 ++ Name.mkSimple X ++ `OK)
  let nam := s!"s1_{F}{R}_{df}{dr}"
  let T := mkAppN (c0 ``Tab1) #[lit C.lo, lit C.hi, c0 ``fX, c0 ``fXB, c0 C.c]
  let tb ← apN ``Tab1.at [(`lo, lit C.lo), (`hi, lit C.hi), (`L, c0 ``fX), (`LB, c0 ``fXB), (`c, c0 C.c), (`tm, lit (ktyp F R)), (`td, lit td)] [.bvar 2, rflB]
  let H := fun (φ : Ph) => mkApp (c0 ``Hv) (mkApp3 (c0 ``hF) (φ.e g td) (c0 C.c) (lit 112))
  let base := fun (K X : Nat) (φ : Ph) => [(`DK, lit DK), (`F, lit F), (`R, lit R), (`df, lit df), (`dr, lit dr), (`K, lit K), (`H, H φ), (`X, lit X)]
  let r0 ← apN ``RB.mkV ((`val, nmE' ``val0 [td]) :: (`E, nmE' ``cellEN [DK, df, dr, td]) :: base 1000 x phX) [nmE' ``val0_ok [td], rflB, .app (e7 s!"{φ.nm}_{df}{dr}_x") (.bvar 1)]
  let rB := fun (ψ : Fam) (v : Va) (ex : Bool) (X : Nat) => do
    let h := Expr.app (e7 s!"{ψ.nm}_{df}{dr}_x") (.bvar 0)
    if ex then apN ``RB.mkV ((`val, v.e) :: (`E, cstE eB) :: base v.K X ψ.ph) [v.ok, rflB, h]
    else apN ``RB.mk1 ((`val, v.e) :: (`e, lit eB) :: base v.K X ψ.ph) [v.ok, rflB, h]
  let pf ← apN ``N1_pair [(`DK, lit DK), (`F, lit F), (`R, lit R), (`df, lit df), (`dr, lit dr), (`p, lit p), (`q, lit q), (`z, lit z), (`E0, lit e0), (`e, lit eB),
    (`K, lit 112), (`v, lit v), (`L, c0 ``fX), (`LB, c0 ``fXB), (`g, lit g), (`c, c0 C.c), (`X, lit x), (`YT, lit yT), (`YF, lit yF), (`U, lit u)]
    [tb, r0, ← rB (ψ true) (vaC td p q true) ex yT, ← rB (ψ false) (vaC td p q false) ex yF, ← rB ψU (vaU td z) exU u, rflB, rflB, rflB]
  let ty := mkApp3 (mkConst ``Chess.Count.CardLE [0]) (c0 ``Board) (mkAppN (c0 ``PosS) #[lit DK, lit F, lit R, lit df, lit dr]) (lit v)
  addT (c7 nam) (.forallE `T T (.forallE `M (ok φ.X) (.forallE `M' (ok (machT td)) ty .default) .default) .default)
    (.lam `T T (.lam `M (ok φ.X) (.lam `M' (ok (machT td)) pf .default) .default) .default)
  logT s!"{nam} {v} surplus {1000000 * q * e0 * (yT + yF) / (p * eb * x)} ppm, {p}/{q}; old term {1000000 * 6 * e0 * u / (32 * z * eb * x)} ppm, exact {exU}, z {z}" 0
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
      logT s!"shared {td}" t0
      for i in kds do
        discard <| addS1 DK F R td (i / 8) (i % 8) sh
        logT s!"  pair {F}{R} {i / 8}{i % 8} done" t0

/-! ## Two checkers -/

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

/-- The patterns; `big`: with the larger factor for all shapes. -/
def famP (DK F R td df dr : Nat) (au : Array AF) (big : Bool) : Fam :=
  let _ := DK
  { X := machP td, top := s!"{if big then "z" else "m"}top{grp6 (ktyp F R)}{td}", nm := s!"P{F}{R}", far := 8
    fl := fun a b f => fileP F R a b f au[f]!.A
    flE := fun a b => .lam `d natT (mkAppN (c0 ``fileP) #[lit F, lit R, lit a, lit b, .bvar 0, (Expr.app (auF df dr) (.bvar 0)).headBeta]) .default
    ph := if big then phMB else phM, lim := 12
    af := fun _ _ f => au[f]! }

def famB2 (F R td z : Nat) : Fam :=
  { X := machT td, top := s!"ytop{grp6 (ktyp F R)}{td}", nm := s!"D{F}{R}", far := 3
    fl := fun df dr => fileB2 F R df dr eB z
    flE := fun df dr => mkAppN (c0 ``fileB2) #[lit F, lit R, lit df, lit dr, lit eB, lit z]
    ph := phMB, keep := 6, lim := 2
    af := fun df dr d => oneBk (fileB2 F R df dr eB z d) [0] }
/-- The surplus for the color `X` with the patterns. -/
def famC3 (F R td df dr p q : Nat) (X : Bool) (au : Array AF) : Fam :=
  { X := machT td, top := s!"xtop{grp6 (ktyp F R)}{td}", nm := s!"D{if X then 1 else 0}_{F}{R}", far := 8
    fl := fun a b f => fileQN F R a b (fun _ _ => eB) (WC3 p q X a b eB) f au[f]!.A
    flE := fun a b => .lam `d natT (mkAppN (c0 ``fileQN) #[lit F, lit R, lit a, lit b, cstE eB, mkAppN (c0 ``WC3) #[lit p, lit q, boolE X, lit a, lit b, lit eB], .bvar 0,
      (Expr.app (auF df dr) (.bvar 0)).headBeta]) .default
    ph := phMS, keep := 6, lim := 24
    af := fun _ _ f => au[f]! }

/-- Pairs with an estimated number of boards below this get the larger factor for all shapes, without runs for the surplus. -/
def thS2 : Nat := 65 * 10 ^ 38

/-- Estimated number of boards with two checkers: one state without the patterns, times the sum of their factors, divided by 26 (compared with 23 pairs: within
30 percent). Only used for the choice of the method. -/
def estS2 (DK F R td df dr : Nat) : CommandElabM Nat := do
  let fl := file1 F R df dr (cellE2 df dr) (ofW2 df dr) fun _ _ => 0
  let φ : Fam := { X := machP td, top := "", nm := "", far := 8, fl := fun _ _ => fl, flE := fun _ _ => .bvar 0, ph := phM, lim := 0, af := fun _ _ _ => default }
  let m ← m7 φ.X
  let (y, e) ← runNum φ (grp6 (ktyp F R)) td df dr
  let ρ := S (Chess.DC.pats DK (qs df dr)) fun q => rT q.ty
  return ρ * (2 ^ m.f1 * 64 * (y * 2 ^ e) / 2 ^ (7 * m.sb + m.ua)) / (26 * 100 * 2 ^ 132 * EwP F R df dr)

/-- `s2_F R_df dr : Tab2 → OK → CardLE (PosP ...) v`. -/
def addS2 (DK F R td df dr z : Nat) (shU : Array (Option Vb)) : CommandElabM Nat := do
  let au := bestAuto DK df dr
  let big := (← estS2 DK F R td df dr) < thS2
  let φ := famP DK F R td df dr au big; let ψ := famB2 F R td z
  let g := grp6 (ktyp F R)
  let sh := (Array.replicate 9 none).set! 8 (some (← topVcF φ g td (φ.flE 100 0)))
  let x ← famPair φ F g td df dr sh
  let u ← famPair ψ F g td df dr shU
  let ρ := S (Chess.DC.pats DK (qs df dr)) fun q => rT q.ty
  let eb := EwB F R df dr eB; let ep := EwP F R df dr
  let C := cfg φ.X
  let ok := c0 (`Chess.C7 ++ Name.mkSimple φ.X ++ `OK)
  let nam := s!"s2_{F}{R}_{df}{dr}"
  let T := mkAppN (c0 ``Tab2) #[lit C.lo, lit C.hi, c0 ``mX, c0 ``mXB, c0 C.c]
  let tb ← apN ``Tab2.at [(`lo, lit C.lo), (`hi, lit C.hi), (`L, c0 ``mX), (`LB, c0 ``mXB), (`c, c0 C.c), (`tm, lit (ktyp F R)), (`td, lit td)] [.bvar 2, rflB]
  let okT := c0 (`Chess.C7 ++ Name.mkSimple ψ.X ++ `OK)
  let r := fun (ψ : Fam) (i : Nat) => Expr.app (e7 s!"{ψ.nm}_{df}{dr}_x") (.bvar i)
  let add := fun (v : Nat) (pf : Expr) => do
    let ty := mkApp3 (mkConst ``Chess.Count.CardLE [0]) (c0 ``Board) (mkAppN (c0 ``PosP) #[lit DK, lit F, lit R, lit df, lit dr]) (lit v)
    addT (c7 nam) (.forallE `T T (.forallE `M ok (.forallE `M' okT ty .default) .default) .default) (.lam `T T (.lam `M ok (.lam `M' okT pf .default) .default) .default)
  if big then
    let den := 1600 * 2 ^ 20 * 2 ^ 112 * z * ep * eb
    let v := cdiv (16 * z * eb * x + 6 * z ^ 2 * ep * (ρ * u)) den
    let pf ← apN ``N2B_pair [(`DK, lit DK), (`F, lit F), (`R, lit R), (`df, lit df), (`dr, lit dr), (`z, lit z), (`e, lit eB), (`K, lit 112),
      (`v, lit v), (`ρ, lit ρ), (`L, c0 ``mX), (`LB, c0 ``mXB), (`g, lit g), (`c, c0 C.c), (`au, auF df dr), (`X, lit x), (`U, lit u)]
      [tb, e7 s!"Au{df}{dr}_ok", rflB, rflB, r φ 1, r ψ 0, e7 s!"Au{df}{dr}_rho", rflB, rflB]
    add v pf
    logT s!"{nam} {v} larger factor for all shapes; old term {1000000 * 6 * z * ep * (ρ * u) / (16 * eb * x)} ppm, z {z}" 0
    return v
  else
    let (p, q) := pqX
    let ψ3 := fun (X : Bool) => famC3 F R td df dr p q X au
    let run := fun (X : Bool) => do famPair (ψ3 X) F g td df dr ((Array.replicate 9 none).set! 8 (some (← topVcF (ψ3 X) g td ((ψ3 X).flE 100 0))))
    let yT ← run true
    let yF ← run false
    let den := 1600 * 2 ^ 20 * 2 ^ 112 * p * z * ep * eb
    let v := cdiv (16 * p * z * eb * x + 16 * q * z * ep * yT + 16 * q * z * ep * yF + 6 * p * z ^ 2 * ep * (ρ * u)) den
    let pf ← apN ``N3_pair [(`DK, lit DK), (`F, lit F), (`R, lit R), (`df, lit df), (`dr, lit dr), (`p, lit p), (`q, lit q), (`z, lit z), (`e, lit eB), (`K, lit 112),
      (`v, lit v), (`ρ, lit ρ), (`L, c0 ``mX), (`LB, c0 ``mXB), (`g, lit g), (`c, c0 C.c), (`au, auF df dr), (`X, lit x), (`YT, lit yT), (`YF, lit yF), (`U, lit u)]
      [tb, e7 s!"Au{df}{dr}_ok", r φ 1, r (ψ3 true) 0, r (ψ3 false) 0, r ψ 0, e7 s!"Au{df}{dr}_rho", rflB, rflB]
    add v pf
    logT s!"{nam} {v} surplus {1000000 * q * ep * (yT + yF) / (p * eb * x)} ppm, {p}/{q}; old term {1000000 * 6 * z * ep * (ρ * u) / (16 * eb * x)} ppm, z {z}" 0
    return v

/-- Squares of `D`'s king (`8 df + dr`) of one type for one square of `M`'s king, two checkers. -/
def addSqP (DK F R : Nat) (kds : List Nat) : CommandElabM Unit := do
  let g := grp6 (ktyp F R)
  let some i0 := kds.head? | return
  let td := ktyp (i0 / 8) (i0 % 8)
  let z ← bestZ [2, 3, 4, 6] (famB2 F R td) (fun z => (z, 1)) g td (i0 / 8) (i0 % 8)
  let lo := kds.foldl (fun a i => min a (min 8 (i / 8 + 3))) 8
  let shU ← famShared (famB2 F R td z) g td lo
  for i in kds do
    if ktyp (i / 8) (i % 8) != td then throwError "types"
    unless adjK F R (i / 8) (i % 8) do discard <| addS2 DK F R td (i / 8) (i % 8) z shU

/-! ## Castling -/

/-- Rights as numbers: 0 none, 1 king's side, 2 queen's side, 3 both. -/
def riN (i : Nat) : Ri := (i % 2 == 1, i / 2 % 2 == 1)
def riE (i : Nat) : Expr := mkApp4 (mkConst ``Prod.mk [0, 0]) (c0 ``Bool) (c0 ``Bool) (boolE (i % 2 == 1)) (boolE (i / 2 % 2 == 1))
def nR (i : Nat) : Nat := (rS (riN i) 0).length
def rsE (i rk : Nat) : Expr := mkApp2 (c0 ``rS) (riE i) (lit rk)
def ptT : Expr := pairT
def rksE (i j : Nat) : Expr := mkApp6 (mkConst ``HAppend.hAppend [0, 0, 0]) (lT ptT) (lT ptT) (lT ptT)
  (mkApp2 (mkConst ``instHAppendOfAppend [0]) (lT ptT) (mkApp (mkConst ``List.instAppend [0]) ptT)) (rsE i 0) (rsE j 7)

/-- The runs for castling: rights `i` of `M`, `j` of `D`. `bad`: 0, or the factor for the bad shapes. -/
def famR (i j F R td z : Nat) : Fam :=
  let mks := rS (riN i) 0 ++ rS (riN j) 7
  let X := machP td
  let fl := fun (df dr : Nat) => if z == 0 then fileR mks F R df dr else fileRB mks F R df dr eB z
  { X, top := s!"rtop{X}{nR i}{nR j}", nm := (if z == 0 then "R" else "Q") ++ s!"{i}{j}_{F}{R}", far := 8
    ph := phR X, lim := 4
    fl := fun df dr => fl df dr
    flE := fun df dr => if z == 0 then mkAppN (c0 ``fileR) #[rksE i j, lit F, lit R, lit df, lit dr]
      else mkAppN (c0 ``fileRB) #[rksE i j, lit F, lit R, lit df, lit dr, lit eB, lit z]
    af := fun df dr d => oneBk (fl df dr d) [0] }

/-- `s3_i j_F R_df dr : Tab3 → OK → CardLE (PosR ...) v`. -/
def addS3 (i j F R df dr z : Nat) : CommandElabM Nat := do
  let td := ktyp df dr
  let φ := famR i j F R td 0; let ψ := famR i j F R td z
  let g := nR i; let h := nR j
  let x ← famPair φ F g h df dr ((Array.replicate 9 none).set! 8 (some (← topVcF φ g h (φ.flE 100 0))))
  let y ← famPair ψ F g h df dr ((Array.replicate 9 none).set! 8 (some (← topVcF ψ g h (ψ.flE 100 0))))
  let eb := EwB F R df dr eB; let ep := EwP F R df dr
  let den := 16 * 2 ^ 20 * 2 ^ 112 * z * ep * eb
  let v := cdiv (16 * z * eb * x + 6 * ep * y) den
  let C := cfg φ.X
  let ok := c0 (`Chess.C7 ++ Name.mkSimple φ.X ++ `OK)
  let phi := φ.ph.e g h
  let T := mkApp4 (c0 ``Tab3) (lit C.lo) (lit C.hi) (c0 C.r) (c0 C.c)
  let tb ← apN ``Tab3.at [(`lo, lit C.lo), (`hi, lit C.hi), (`L, c0 C.r), (`c, c0 C.c), (`tm, lit (ktyp F R)), (`td, lit td), (`nw, lit g), (`nb, lit h)] [.bvar 1, rflB]
  let pf ← apN ``S3_pair [(`mw, rsE i 0), (`mb, rsE j 7), (`F, lit F), (`R, lit R), (`df, lit df), (`dr, lit dr), (`e, lit eB), (`z, lit z), (`c, c0 C.c), (`K, lit 112), (`φ, phi),
    (`X, lit x), (`Y, lit y), (`v, lit v)] [tb, .app (e7 s!"{φ.nm}_{df}{dr}_x") (.bvar 0), .app (e7 s!"{ψ.nm}_{df}{dr}_x") (.bvar 0), rflB, rflB]
  let ty := mkApp3 (mkConst ``Chess.Count.CardLE [0]) (c0 ``Board) (mkAppN (c0 ``PosR) #[rsE i 0, rsE j 7, lit F, lit R, lit df, lit dr]) (lit v)
  let nam := s!"s3_{i}{j}_{F}{R}_{df}{dr}"
  addT (c7 nam) (.forallE `T T (.forallE `M ok ty .default) .default) (.lam `T T (.lam `M ok pf .default) .default)
  logT s!"{nam} {v} bad per mille {1000 * 6 * ep * y / (16 * z * eb * x)}, z {z}" 0
  return v

/-- Pairs of kings of a case that are not trivial. -/
def casPairs (i j : Nat) : List (Nat × Nat × Nat × Nat) :=
  let mks := rS (riN i) 0 ++ rS (riN j) 7
  (kS (riN i) 0).flatMap fun p => (kS (riN j) 7).filterMap fun q =>
    if adjK p.1 p.2 q.1 q.2 || mks.contains p || mks.contains q then none else some (p.1, p.2, q.1, q.2)

def addCas (i j lo n : Nat) : CommandElabM Unit := do
  for (F, R, df, dr) in ((casPairs i j).drop lo).take n do
    let td := ktyp df dr
    let z ← bestZ [2, 3, 4] (fun z => famR i j F R td z) (fun z => (1, z)) (nR i) (nR j) df dr
    discard <| addS3 i j F R df dr z

/-! ## Assembly -/

/-- The bound in the type `... → CardLE P v` of a theorem. -/
def valOf (n : Name) : CommandElabM Nat := do
  let some ci := (← getEnv).find? n | throwError "no {n}"
  let mut t := ci.type
  while t.isForall do t := t.bindingBody!
  match t.appArg! with
  | .lit (.natVal v) => return v
  | _ => throwError "value of {n}"

/-- Numerals without `OfNat`. -/
def rawN (e : Expr) : Expr := e.replace fun e => if e.isAppOfArity ``OfNat.ofNat 3 then some e.appFn!.appArg! else none

/-- Proof of a hypothesis of a generated theorem from `h : Hy`, chosen by its type. -/
def hyE (h : Expr) (ty : Expr) : CommandElabM Expr := do
  let some ci := (← getEnv).find? `Chess.R7.Hy.mk | throwError "no Hy"
  let mut t := ci.type; let mut i := 0
  while t.isForall do
    if rawN t.bindingDomain! == ty then return .proj `Chess.R7.Hy i h
    t := t.bindingBody!; i := i + 1
  throwError "hypothesis {ty}"

/-- Applies the generated theorem `n` to `h : Hy`. -/
def useHy (h : Expr) (n : Name) : CommandElabM Expr := do
  let some ci := (← getEnv).find? n | throwError "no {n}"
  let mut t := ci.type; let mut e := c0 n
  while t.isForall do
    e := .app e (← hyE h t.bindingDomain!)
    t := t.bindingBody!
  return e

/-- `sq_F R : Hy → SqN 4 F R [...]`. -/
def addSq (F R : Nat) : CommandElabM Unit := do
  let h := Expr.bvar 0
  let mut cs : List Nat := []
  let mut ps : List (Expr ⊕ (Expr × Expr × Nat × Nat)) := []
  for i in List.range 32 do
    let df := i / 8; let dr := i % 8
    if adjK F R df dr then
      cs := cs ++ [0]; ps := ps ++ [.inl rflB]
    else
      let n1 := c7 s!"s1_{F}{R}_{df}{dr}"; let n2 := c7 s!"s2_{F}{R}_{df}{dr}"
      let v1 ← valOf n1; let v2 ← valOf n2
      cs := cs ++ [v1 + v2]; ps := ps ++ [.inr (← useHy h n1, ← useHy h n2, v1, v2)]
  let csE := lnE cs
  let P := mkApp4 (c0 ``Pa) (lit 4) (lit F) (lit R) csE
  let mut pf := mkApp (c0 ``lt_zero) P
  for (p, i) in ps.zipIdx do
    let df := lit (i / 8); let dr := lit (i % 8); let c := lit (cs[i]!)
    let A := isTrue (mkApp4 (c0 ``adjK) (lit F) (lit R) df dr)
    let B := mkApp6 (c0 ``PairN) (lit 4) (lit F) (lit R) df dr c
    let q ← match p with
      | .inl e => pure (mkApp3 (c0 ``Or.inl) A B e)
      | .inr (a, b, v1, v2) => do
        let r ← apN ``pairN_mk [(`DK, lit 4), (`F, lit F), (`R, lit R), (`df, df), (`dr, dr), (`c1, lit v1), (`c2, lit v2), (`c, c)] [a, b, rflB]
        pure (mkApp3 (c0 ``Or.inr) A B r)
    pf := mkApp4 (c0 ``lt_snoc) P (lit i) pf q
  let Hy := c0 `Chess.R7.Hy
  addT (c7 s!"sq_{F}{R}") (.forallE `h Hy (mkApp4 (c0 ``SqN) (lit 4) (lit F) (lit R) csE) .default)
    (.lam `h Hy (← apN ``SqN.of [(`DK, lit 4), (`F, lit F), (`R, lit R), (`cs, csE)] [pf]) .default)
  logT s!"sq_{F}{R} {cs.foldl (· + ·) 0}" 0

/-- Table of the values for castling. -/
def casTab : CommandElabM (List (List Nat)) := do
  let mut out : List (List Nat) := []
  for i in List.range 4 do for j in List.range 4 do
    let mut l : Array Nat := Array.replicate (if (i == 0) != (j == 0) then 64 else if i + j == 0 then 0 else 1) 0
    if i + j != 0 then
      for (F, R, df, dr) in casPairs i j do
        l := l.set! ((if i == 0 then 8 * F + R else 0) + if j == 0 then 8 * df + dr else 0) (← valOf (c7 s!"s3_{i}{j}_{F}{R}_{df}{dr}"))
    out := out ++ [l.toList]
  return out

/-- `cas : Hy → CasOK (cvL casL)`. -/
def addCasOK : CommandElabM Unit := do
  let L ← casTab
  addE (c7 "casL") (lT (lT natT)) (llE L)
  let v := mkApp (c0 ``cvL) (e7 "casL")
  let ord := [0, 1, 2, 3]
  let riT := mkApp2 (mkConst ``Prod [0, 0]) (c0 ``Bool) (c0 ``Bool)
  let ne := fun (a b : Expr) => mkApp3 (mkConst ``Ne [1]) riT a b
  let hyp := fun (x y : Expr) => mkApp2 (c0 ``Or) (ne x (c0 ``no2)) (ne y (c0 ``no2))
  -- chain over a list; `P` takes the element
  let chain := fun (α P : Expr) (xs : List (Expr × Expr)) => Id.run do
    let mut pf := mkApp2 (c0 ``all_nil) α P
    let mut l := listE α []
    for (a, p) in xs.reverse do
      pf := mkApp6 (c0 ``all_cons) α P a l p pf
      l := mkApp3 (mkConst ``List.cons [0]) α a l
    return pf
  let ptE := fun (p : Nat × Nat) => pairE p
  let P1 := Expr.lam `x riT (.forallE `y riT (.forallE `hy (mkApp5 (mkConst ``Membership.mem [0, 0]) riT (mkApp (mkConst ``List [0]) riT)
      (mkApp (mkConst ``List.instMembership [0]) riT) (c0 ``all2) (.bvar 0))
    (.forallE `h (hyp (.bvar 2) (.bvar 1)) (mkApp3 (c0 ``CaP) v (.bvar 3) (.bvar 2)) .default) .default) .default) .default
  let mut r1 : List (Expr × Expr) := []
  for i in ord do
    let xi := riE i
    let P2 := Expr.lam `y riT (.forallE `h (hyp xi (.bvar 0)) (mkApp3 (c0 ``CaP) v xi (.bvar 1)) .default) .default
    let mut r2 : List (Expr × Expr) := []
    for j in ord do
      let yj := riE j
      let mks := rS (riN i) 0 ++ rS (riN j) 7
      let body ← if i + j == 0 then
          -- excluded
          pure (mkApp2 (mkConst ``absurd [0]) (hyp xi yj) (mkApp3 (c0 ``CaP) v xi yj) |>.app (.bvar 0) |>.app
            (mkApp2 (c0 ``no_no) xi (rfE riT xi)))
        else do
          let leaf := fun (p q : Nat × Nat) => do
            let A := isTrue (mkApp4 (c0 ``adjK) (lit p.1) (lit p.2) (lit q.1) (lit q.2))
            let c := (L[4 * i + j]!)[(if i == 0 then 8 * p.1 + p.2 else 0) + if j == 0 then 8 * q.1 + q.2 else 0]!
            let B := mkApp3 (mkConst ``Chess.Count.CardLE [0]) (c0 ``Board) (mkAppN (c0 ``PosR) #[rsE i 0, rsE j 7, lit p.1, lit p.2, lit q.1, lit q.2]) (lit c)
            if adjK p.1 p.2 q.1 q.2 then pure (mkApp3 (c0 ``Or.inl) A B rflB)
            else if mks.contains p || mks.contains q then
              pure (mkApp3 (c0 ``Or.inr) A B (mkAppN (c0 ``posR_none) #[rsE i 0, rsE j 7, lit p.1, lit p.2, lit q.1, lit q.2, lit c, rflB]))
            else pure (mkApp3 (c0 ``Or.inr) A B (← useHy (.bvar 1) (c7 s!"s3_{i}{j}_{p.1}{p.2}_{q.1}{q.2}")))
          let fst := fun (e : Expr) => Expr.proj ``Prod 0 e; let snd := fun (e : Expr) => Expr.proj ``Prod 1 e
          let Pq := fun (p0 : Expr) => let p := p0.liftLooseBVars 0 1; Expr.lam `q ptT (mkApp2 (c0 ``Or) (isTrue (mkApp4 (c0 ``adjK) (fst p) (snd p) (fst (.bvar 0)) (snd (.bvar 0))))
            (mkApp3 (mkConst ``Chess.Count.CardLE [0]) (c0 ``Board) (mkAppN (c0 ``PosR) #[rsE i 0, rsE j 7, fst p, snd p, fst (.bvar 0), snd (.bvar 0)])
              (mkAppN v #[xi, yj, fst p, snd p, fst (.bvar 0), snd (.bvar 0)]))) .default
          let ksq := kS (riN j) 7
          let Pp := Expr.lam `p ptT (.forallE `q ptT (.forallE `hq (mkApp5 (mkConst ``Membership.mem [0, 0]) ptT (lT ptT)
              (mkApp (mkConst ``List.instMembership [0]) ptT) (mkApp2 (c0 ``kS) yj (lit 7)) (.bvar 0))
            ((mkApp ((Pq (.bvar 2))) (.bvar 1)).headBeta) .default) .default) .default
          let rs ← (kS (riN i) 0).mapM fun p => do
            let qs ← ksq.mapM fun q => return (ptE q, ← leaf p q)
            return (ptE p, chain ptT (Pq (ptE p)) qs)
          pure (chain ptT Pp rs)
      r2 := r2 ++ [(yj, Expr.lam `hh (hyp xi yj) body .default)]
    r1 := r1 ++ [(xi, chain riT P2 r2)]
  let pf := mkApp2 (c0 ``CasOK.of) v (chain riT P1 r1)
  let Hy := c0 `Chess.R7.Hy
  addT (c7 "cas") (.forallE `h Hy (mkApp (c0 ``CasOK) v) .default) (.lam `h Hy pf .default)
  logT "castling" 0

/-- `count7 : Hy → ∃ f : reachable positions → Fin N, injective`. -/
def addFinal : CommandElabM Unit := do
  let mut L : List (List Nat) := []
  for i in List.range 64 do
    let some ci := (← getEnv).find? (c7 s!"sq_{i / 8}{i % 8}") | throwError "no square {i}"
    let mut t := ci.type
    while t.isForall do t := t.bindingBody!
    let mut l := t.appArg!; let mut a : List Nat := []
    while l.isAppOf ``List.cons do
      let .lit (.natVal v) := l.getAppArgs[1]! | throwError "value"
      a := a ++ [v]; l := l.getAppArgs[2]!
    L := L ++ [a]
  let C ← casTab
  let N := 4 * (L.map List.sum).sum + (2 * castN (cvL C) + epN7)
  addE (c7 "sqL") (lT (lT natT)) (llE L)
  let h := Expr.bvar 0
  let nil := listE natT []
  let P := natLam `i (mkApp4 (c0 ``SqN) (lit 4) (mkApp2 (c0 ``Nat.div) (.bvar 0) (lit 8)) (mkApp2 (c0 ``Nat.mod) (.bvar 0) (lit 8))
    (mkApp4 (mkConst ``List.getD [0]) (lT natT) (e7 "sqL") (.bvar 0) nil))
  let mut pf := mkApp (c0 ``lt_zero) P
  for i in List.range 64 do
    pf := mkApp4 (c0 ``lt_snoc) P (lit i) pf (.app (e7 s!"sq_{i / 8}{i % 8}") h)
  let e ← apN ``final7 [(`L, e7 "sqL"), (`C, e7 "casL"), (`N, lit N)] [pf, .app (e7 "cas") h, rflB]
  let e := Expr.lam `h (c0 `Chess.R7.Hy) e .default
  addI (c7 "count7") e
  logT s!"total {N}" 0
  logInfo m!"total {N}: pairs {4 * (L.map List.sum).sum}, castling {2 * castN (cvL C)}, en passant {epN7}"

/-- Square of `M`'s king, types of the square of `D`'s king. -/
elab "r7_s1 " f:num r:num ts:num+ : command => addSqS 4 f.getNat r.getNat (ts.toList.map (·.getNat))
/-- Only one pair, for tests. -/
elab "r7_s1_test " f:num r:num a:num b:num : command => addSqS 4 f.getNat r.getNat [ktyp a.getNat b.getNat] [8 * a.getNat + b.getNat]
elab "r7_au " a:num b:num : command => addAu 4 a.getNat b.getNat
elab "r7_s2 " f:num r:num ks:num+ : command => addSqP 4 f.getNat r.getNat (ks.toList.map (·.getNat))

/-- Values at the end for castling: machine, rooks of `M`, rooks of `D`. -/
elab "r7_rtop " x:str a:num b:num : command => addTopR x.getString a.getNat b.getNat
/-- Castling: rights of `M` and `D`, first pair, number of pairs. -/
elab "r7_cas " i:num j:num lo:num n:num : command => addCas i.getNat j.getNat lo.getNat n.getNat

elab "r7_sq " f:num r:num : command => addSq f.getNat r.getNat
elab "r7_casok" : command => addCasOK
elab "r7_final" : command => addFinal

end Chess.R7.Gen
