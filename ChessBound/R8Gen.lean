import ChessBound.R8Aut
import ChessBound.R8Cfg
import ChessBound.R8Pair
import ChessBound.R8Mix
import ChessBound.R8Run
/-!
# Programs that write the pairs of kings, two checkers, lines on the file and the rank of `D`'s king

As `addS2` of `R7RunGen` with the files `fileQV`, `fileL`, the constants of the own table and the machines `F2`, `J2` for the values; surplus and old term with
the smallest machines `Et`, `It` for the old constants. Results `s8_F R_df dr`. Nothing here is trusted.
-/

namespace Chess.R7.V.Gen
open Lean Elab Command Meta Chess Chess.Count Chess.R5 Chess.R6 Chess.R7 Chess.R5.Gen Chess.R6.Gen Chess.R7.Gen

/-- The file with the inner states `T` only, numbered from 0: the native step takes at most 64 inner states. -/
def subF (f : Fr) (T : List Nat) : Fr :=
  let ix := fun (s : Nat) => (T.idxOf? s).getD 63
  let mv := fun (t : Tm) => match t with
    | .em e j => Tm.em e (ix j) | .of o w j => .of o w (ix j) | .pn e j => .pn e (ix j) | .wp e j => .wp e (ix j) | .kd j => .kd (ix j) | .km j => .km (ix j)
  { f with
    cs := f.cs.map fun c => ⟨c.p, T.map fun s => (c.tm s).map mv⟩
    inn := f.inn.map fun l => (l.filter T.contains).map ix
    out := T.map fun s => f.out.getD s none }

/-- As `stepNB`, block by block. -/
def stepB (m : M7) (d : Nat) (f : Fr) (bs : Array Bk) (V : Array (Array Nat)) : IO (Array (Array Nat)) := do
  let N := 8 * bs.size
  let mut W : Array (Array Nat) := #[]
  for b in List.range bs.size do
    let B := bs[b]!
    if B.T.length > 63 then throw (IO.userError "too many inner states in a block")
    let W1 ← stepNB m d (subF f B.T) (B.Lo.filterMap id) V N
    if b == 0 then W := W1.map fun x => (Array.range N).map fun j => x.getD j 0
    else W := (Array.range W.size).map fun i => (List.range 8).foldl (fun x j => x.set! (8 * b + j) (W1[i]!.getD (8 * b + j) 0)) W[i]!
  return W

def idxL (l : List Nat) (x : Nat) : Nat := (l.idxOf? x).getD 0

/-- File `d = 7 - k` for all blocks. -/
def stepP8 (X nam : String) (f0 : Fr) (flE topE : Expr) (af : AF8) (v : Chess.R7.Gen.Vb) (low : Bool) : CommandElabM Chess.R7.Gen.Vb := do
  let m ← m7 X
  let d := 7 - v.k
  let c := cnt7 m d; let c' := cnt7 m (d+1); let n := depth c; let n' := depth c'
  let f := f0.base
  let fN := s!"{nam}_f{d}"
  addE (c7 fN) frT (frE f)
  let fld := Expr.app flE (lit d)
  addT (c7 (fN ++ "_eq")) (eqE frT (mkApp (c0 ``Fr.base) fld) (e7 fN)) (rfE frT (e7 fN))
  let mxE := listE lt2T (af.mx.map lpE)
  let mxT := lT lt2T
  -- combinations
  let H0 := hcE X topE flE v.k
  let mut Qs := v.Qs; let mut h := v.h; let mut L := v.L; let mut e := v.e; let mut en := v.en; let mut V := v.V
  unless af.mx.isEmpty do
    let s := bits (af.mx.foldl (fun a l => max a (l.map (·.1)).sum) 1)
    let N := af.mx.length
    let mut Qn : List Expr := []
    let nb := (N + 7) / 8
    let H := .lam `t natT (mkApp2 (c0 ``mixF) mxE (.app (H0.liftLooseBVars 0 1) (.bvar 0))) .default
    let LoB := fun (b : Nat) => (List.range 8).map fun i => if 8 * b + i < N && af.rows.contains (8 * b + i) then some (8 * b + i) else none
    -- the chosen blocks
    let srcB := fun (b : Nat) => (((LoB b).filterMap id).flatMap fun j => (af.mx.getD j []).map (·.2 / 8)).eraseDups
    for b in List.range nb do
      let Lo := LoB b
      let sr := srcB b
      if sr.length > 8 then throwError "too many blocks"
      let mx' := (List.range N).map fun j => if Lo.contains (some j) then (af.mx.getD j []).map fun y => (y.1, 8 * idxL sr (y.2 / 8) + y.2 % 8) else []
      let xN := s!"{nam}_X{d}_{b}"
      addX xN s mx' Lo
      let Q8 := (List.range 8).map fun i => match sr[i]? with | some q => Qs[q]! | none => mkApp (c0 ``zP) (lit n')
      addE (c7 s!"{nam}_M{d}_{b}") (ptrT n') (mkAppN (e7 s!"{X}_Y{d+1}") (#[e7 xN] ++ Q8.toArray))
      Qn := Qn ++ [e7 s!"{nam}_M{d}_{b}"]
    let mut hs : List (List Nat × Expr) := []
    for b in List.range nb do
      let Lo := LoB b
      let sr := srcB b
      let mx' := (List.range N).map fun j => if Lo.contains (some j) then (af.mx.getD j []).map fun y => (y.1, 8 * idxL sr (y.2 / 8) + y.2 % 8) else []
      let xN := s!"{nam}_X{d}_{b}"
      let Lb := Lo.filterMap id
      if Lb.isEmpty then continue
      let qs := (List.range 8).map fun i => sr.getD i Qs.length
      let Q8 := (List.range 8).map fun i => match sr[i]? with | some q => Qs[q]! | none => mkApp (c0 ``zP) (lit n')
      let hb ← apN ``mixBlkS ([(`n, lit n'), (`m, lit c'), (`s, lit s), (`e, e), (`L, lnE L), (`L', lnE Lb), (`H, H0), (`mx, mxE), (`mx', listE lt2T (mx'.map lpE)),
        (`Y, e7 s!"{X}_Y{d+1}"), (`F, e7 xN), (`Lo, listE optT (Lo.map optE)), (`Qp, qsE n' Qs), (`qs, lnE qs), (`Qs, qsE n' Qn), (`b, lit b)] ++
          (List.range 8).map fun i => (Name.mkSimple s!"Q{i}", Q8[i]!))
        [e7 s!"{X}_Y{d+1}_eq", e7 (xN ++ "_ok"), h, rfE (lT (ptrT n')) (qsE n' Q8), rflB, mkApp2 (mkConst ``Eq.refl [1]) (c0 ``Bool) (c0 ``false), rflB, rflB,
          rfE (ptrT n') Qn[b]!, rflB]
      hs := hs ++ [(Lb, hb)]
    let V' := mkApp2 (c0 ``VB) (lit n') (qsE n' Qn)
    let (L1, h1) ← joinE (c0 ``Pb7) (lit c') V' H (mulP e s) hs
    Qs := Qn; h := h1; L := L1; e := mulP e s; en := en * 2 ^ s; V := mixN s af.mx V
  -- the file
  let W ← tim 0 (do let W ← stepB m d f af.bs V; if (W[0]!.getD 0 0) == 1 then { logT "" 0 }; return W)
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
  return Chess.R7.Gen.Vb.mk Qn h1 L1 e' (en * 2 ^ (m.sb + s)) V' (v.k + 1) δ ""
where
  andRfl : List Expr → Expr
    | [] => c0 ``True.intro
    | [x] => rfE natT x
    | x :: l => mkApp4 (c0 ``And.intro) (eqE natT x x) (andT l) (rfE natT x) (andRfl l)
  andT : List Expr → Expr
    | [] => c0 ``True
    | [x] => eqE natT x x
    | x :: l => mkApp2 (c0 ``And) (eqE natT x x) (andT l)

/-- The result of a run: `nam_x : OK → S (range 8) VF7 ≤ X`, returns `X`. -/
def finRun8 (X top nam : String) (F g td : Nat) (φ : Ph) (topE flE Vx x : Expr) (p : Expr) (J L : List Nat) (h e : Expr) (en val : Nat) : CommandElabM Nat := do
  let m ← m7 X
  let c := cnt7 m 0
  tim 4 <| addT (c7 (nam ++ "_v")) (isTrue (mkApp2 (c0 ``Nat.beq) x (lit val))) rflB
  let f7 ← apN ``finJ [(`p, p), (`m, lit c), (`L, lnE L), (`V, Vx), (`H, hcE X topE flE 8), (`e, e), (`v, lit val), (`J, lnE J)]
    [h, mkApp3 (c0 ``Nat.le_of_ble_eq_true) (lit 1) (lit c) rflB, rflB,
      mkApp3 (c0 ``Nat.eq_of_beq_eq_true) x (lit val) (e7 (nam ++ "_v"))]
  let E := 2 ^ (7 * m.sb + m.ua); let E' := 2 ^ m.f1
  let X0 := E' * 64 * (en * val) / E
  addT (c7 (nam ++ "_fl")) (isTrue (mkApp2 (c0 ``flB) (lit F) flE)) rflB
  let C := fun (s : String) => c0 (`Chess.C7 ++ Name.mkSimple X ++ Name.mkSimple s)
  let phi := φ.e g td
  let cE := c0 (cfg8 X).c
  let n := lit (depth m.top.size)
  let ble := fun (a b : Nat) => mkApp3 (c0 ``Nat.le_of_ble_eq_true) (lit a) (lit b) rflB
  let pf ← apN ``runJ [(`J, lnE J), (`c, cE), (`K, lit 112), (`sg, C "sg"), (`φ, phi), (`w, lit 80), (`lam, lit 6), (`n, n), (`V, C "L8"), (`B, e7 s!"{X}_BM"),
    (`E, lit E), (`E', lit E'), (`T, e7 (top ++ "T")), (`F, lit F), (`fl, flE), (`e, e), (`v, lit val), (`X, lit X0)]
    [.bvar 0, e7 (top ++ "_ok"), ble (F + 1) 8, e7 (nam ++ "_fl"), f7, ble X0 X0]
  let hv := mkApp2 (c0 ``Hv) (mkApp3 (c0 ``hF) phi cE (lit 112))
  let ty := mkApp4 (mkConst ``LE.le [0]) natT (c0 ``instLENat)
    (mkApp3 (mkConst ``Chess.Count.S [0]) natT (lnE J) (natLam `j
      (mkApp3 (mkConst ``Chess.Count.S [0]) natT (mkApp (c0 ``List.range) (lit 8)) (natLam `s (mkAppN (c0 ``VF7) #[.app (c0 ``Hv) (mkApp3 (c0 ``hF) phi cE (lit 112)), flE, lit 8,
        mkApp4 (c0 ``PS.mk) (lit 0) (lit 0) (lit 0) (lit 0), mkApp2 (c0 ``Nat.mul) (lit 2) (.bvar 1), .bvar 0]))))) (lit X0)
  let _ := hv
  addT (c7 (nam ++ "_x")) (.forallE `M (C "OK") ty .default) (.lam `M (C "OK") pf .default)
  return X0

/-- One pair of a family, from the shared vectors. -/
def famPair8 (φ : Fam) (J : List Nat) (af : Array AF8) (F g td df dr : Nat) (sh : Array (Option Chess.R7.Gen.Vb)) : CommandElabM Nat := do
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
  let ev := fun (d : Nat) => (af[d]!.bs.toList.map fun B => (B.Lo.filterMap id).length).sum
  for k in List.range b do
    let d := b - 1 - k
    let n := ev d; let nx := if d == 0 then 0 else ev (d - 1)
    acc := acc + n
    let low := d ≥ 1 && (acc ≥ φ.lim || acc + nx > φ.lim)
    v ← stepP8 X nam (φ.fl df dr d) flE topE af[d]! v low
    if low then
      acc := 0
      v ← storeB X s!"{nam}_V{d}" topE flE v φ.keep
    logT s!"{nam} file {d}, evaluations {n}{if low then ", stored" else ""}" 0
  logT s!"{nam}: ms for numbers, packing, functions, tables, checks {← tmRef.get}" 0
  tmRef.set (Array.replicate 6 0)
  let val := (J.map fun j => dsN7 v.V[0]![2 * j]!).sum
  let c := cnt7 m 0
  let Vx := mkApp2 (c0 ``VB) (lit (depth c)) (qsE (depth c) v.Qs)
  let x := mkApp3 (mkConst ``Chess.Count.S [0]) natT (lnE J) (natLam `j (mkApp (c0 ``dsum7)
    (mkApp4 (c0 ``VB) (lit (depth c)) (qsE (depth c) v.Qs) (mkApp2 (c0 ``Nat.mul) (lit 2) (.bvar 0)) (lit 0))))
  finRun8 X φ.top nam F g td φ.ph topE flE Vx x (mkApp2 (c0 ``Nat.add) (c0 ``Pb7) (lit v.δ)) J v.L v.h v.e v.en val

/-! ## The runs -/

def machV (td : Nat) : String := if td < 3 then "F2" else "J2"
def c8 (s : String) : Name := `Chess.R8 ++ Name.mkSimple s
/-- Factors: good shapes, all shapes, surplus and old term for the old constants. -/
def ph8 : Ph := .fac ``Chess.R8.gX Chess.R8.gX
def ph8B : Ph := .fac ``Chess.R8.gXB Chess.R8.gXB
def ph8Y : Ph := .fac ``Chess.R8.sY Chess.R8.sY
def ph8U : Ph := .fac ``Chess.R8.sU Chess.R8.sU

/-- Values at the end for a group of the type of `M`'s king and a type of `D`'s king. -/
def addTop8 (g td : Nat) : CommandElabM Unit := do
  addTopL (machV td) s!"gtop{g}{td}" ph8 g td
  addTopL (machV td) s!"htop{g}{td}" ph8B g td
  addTopL (machT td) s!"utop{g}{td}" ph8Y g td
  addTopL (machT td) s!"vtop{g}{td}" ph8U g td

def cEE (DK df dr : Nat) : Expr := nmE' ``cE [DK, df, dr]
def VxE (DK df dr : Nat) : Expr := nmE' ``Vx [DK, df, dr]
def VcE (p q : Nat) (X : Bool) : Expr := mkAppN (c0 ``Vc) #[lit p, lit q, boolE X, lit eB]
def VbE (z : Nat) : Expr := nmE' ``Chess.R7.V.Vb [eB, z]

/-- Constants for the automaton of a square of `D`'s king with the check, and the sum of the factors. -/
def auC8 (df dr : Nat) : Expr := e7 s!"Av{df}{dr}"
def auF8 (df dr : Nat) : Expr := natLam `d (mkApp4 (mkConst ``List.getD [0]) (c0 ``Au) (auC8 df dr) (.bvar 0) (c0 ``Chess.R7.instInhabitedAu.default))
def addAu8 (DK df dr : Nat) : CommandElabM Unit := do
  let some (c, a) := best8 DK df dr | throwError "no automaton"
  addE (c7 s!"Av{df}{dr}") (lT (c0 ``Au)) (listE (c0 ``Au) (a.toList.map fun x => Chess.R7.Gen.auE x.A))
  addT (c7 s!"Av{df}{dr}_ok") (mkApp5 (c0 ``AuJ) (lit DK) (lit df) (lit dr) (lnE (firstJ (a.map (·.A)))) (auF8 df dr)) rflB
  let D := a.toList.map (·.D) ++ [(let x := a[7]!; if x.mx.isEmpty then x.rows else (x.rows.flatMap fun s => (x.mx.getD s []).map (·.2)).eraseDups)]
  addE (c7 s!"Av{df}{dr}_D") (lT (lT natT)) (llE D)
  addE (c7 s!"Av{df}{dr}_T") (lT (lT natT)) (llE (a.toList.map (·.T)))
  addT (c7 s!"Av{df}{dr}_pr") (isTrue (mkAppN (c0 ``prA) #[lit DK, lit df, lit dr, lnE (firstJ (a.map (·.A))), auF8 df dr, e7 s!"Av{df}{dr}_D", e7 s!"Av{df}{dr}_T"])) rflB
  let ρ := S (Chess.DC.pats DK (qs df dr)) fun q => rT q.ty
  let l := mkApp3 (mkConst ``Chess.Count.S [0]) (c0 ``Chess.DC.Pat) (mkApp2 (c0 ``Chess.DC.pats) (lit DK) (mkApp2 (c0 ``qs) (lit df) (lit dr)))
    (.lam `q (c0 ``Chess.DC.Pat) (mkApp (c0 ``rT) (mkApp (c0 ``Chess.DC.Pat.ty) (.bvar 0))) .default)
  addT (c7 s!"Av{df}{dr}_rho") (mkApp4 (mkConst ``LE.le [0]) natT (c0 ``instLENat) l (lit ρ)) (mkApp3 (c0 ``Nat.le_of_ble_eq_true) l (lit ρ) rflB)
  logT s!"automaton {df}{dr}: cut {c}, inner states {cost8 a}, blocks {nblk8 a}" 0

/-- A family with the automaton; `EV`: factors and weights with their expressions. -/
def famV (X top nm : String) (ph : Ph) (lim keep : Nat) (E : Nat → Nat → Nat) (V : Nat → Nat → Fl → Fl → Nat) (eE eV : Expr) (DK F R df dr : Nat) (af : Array AF8) : Fam :=
  { X, top, nm, far := 8, ph, lim, keep
    fl := fun a b f => fileQP E V DK F R a b f af[f]!.A af[f]!.T
    flE := fun a b => .lam `d natT (mkAppN (c0 ``fileQP) #[eE, eV, lit DK, lit F, lit R, lit a, lit b, .bvar 0, (Expr.app (auF8 df dr) (.bvar 0)).headBeta,
      mkApp4 (mkConst ``List.getD [0]) (lT natT) (e7 s!"Av{df}{dr}_T") (.bvar 0) (listE natT [])]) .default
    af := fun _ _ _ => default }

def famX8 (DK F R td df dr : Nat) (af : Array AF8) (big : Bool) : Fam :=
  famV (machV td) s!"{if big then "h" else "g"}top{grp6 (ktyp F R)}{td}" s!"X{F}{R}" (if big then ph8B else ph8) 12 Nv.keepB (cE DK df dr) (Vx DK df dr) (cEE DK df dr) (VxE DK df dr)
    DK F R df dr af
/-- The surplus for the color `X`: the automaton of `R7RunGen` without the bit. -/
def famC8 (DK F R td df dr p q : Nat) (X : Bool) (au : Array AF) : Fam :=
  { X := machT td, top := s!"utop{grp6 (ktyp F R)}{td}", nm := s!"Y{if X then 1 else 0}_{F}{R}", far := 8
    fl := fun a b f => fileQN F R a b (fun _ _ => eB) (Wc p q X DK a b eB) f au[f]!.A
    flE := fun a b => .lam `d natT (mkAppN (c0 ``fileQN) #[lit F, lit R, lit a, lit b, cstE eB, mkAppN (c0 ``Wc) #[lit p, lit q, boolE X, lit DK, lit a, lit b, lit eB], .bvar 0,
      (Expr.app (auF df dr) (.bvar 0)).headBeta]) .default
    ph := ph8Y, keep := 6, lim := 24
    af := fun _ _ f => au[f]! }

/-- States that are needed before file `d`, without patterns. -/
def demL (DK df dr d : Nat) : List Nat :=
  if d == 0 then [0]
  else if d == df + 1 then [(lnX DK df dr true 1 1).toNat]
  else if lvF DK df dr d 1 then [0, 1] else [0]

/-- The old term: no patterns. -/
def famU8 (DK F R td z : Nat) : Fam :=
  let fl := fun (df dr : Nat) => fileL (fun _ _ => eB) (Chess.R7.V.Vb eB z) DK F R df dr fun _ _ => 0
  { X := machT td, top := s!"vtop{grp6 (ktyp F R)}{td}", nm := s!"U{F}{R}", far := DK + 1
    fl := fl
    flE := fun df dr => mkAppN (c0 ``fileL) #[cstE eB, VbE z, lit DK, lit F, lit R, lit df, lit dr, cstE 0]
    ph := ph8U, keep := 6, lim := 4
    af := fun df dr d => oneBk (fl df dr d) (demL DK df dr d) }

/-- Pairs with an estimated number of boards below this get the larger factor for all shapes, without runs for the surplus. -/
def thV : Nat := 20 * 10 ^ 38

/-- Estimated number of boards with two checkers, one state without the patterns; only for the choice of the method. -/
def estV (DK F R td df dr : Nat) : CommandElabM Nat := do
  let fl := file1 F R df dr (cellE2 df dr) (ofW2 df dr) fun _ _ => 0
  let φ : Fam := { X := machV td, top := "", nm := "", far := 8, fl := fun _ _ => fl, flE := fun _ _ => .bvar 0, ph := ph8, lim := 0, af := fun _ _ _ => default }
  let m ← m7 φ.X
  let (y, e) ← runNum φ (grp6 (ktyp F R)) td df dr
  let ρ := S (Chess.DC.pats DK (qs df dr)) fun q => rT q.ty
  return ρ * (2 ^ m.f1 * 64 * (y * 2 ^ e) / 2 ^ (7 * m.sb + m.ua)) / (26 * 100 * 2 ^ 132 * EwP F R df dr)

/-- `s8_F R_df dr : Tab2 → OK → OK → CardLE (PosP ...) v`. -/
def addS8 (DK F R td df dr z : Nat) (af : Array AF8) (shU : Array (Option Chess.R7.Gen.Vb)) : CommandElabM Nat := do
  let big := (← estV DK F R td df dr) < thV
  let φ := famX8 DK F R td df dr af big; let ψ := famU8 DK F R td z
  let g := grp6 (ktyp F R)
  let J := firstJ (af.map (·.A))
  let x ← famPair8 φ J af F g td df dr ((Array.replicate 9 none).set! 8 (some (← topVcF φ g td (φ.flE 100 0))))
  let u ← famPair ψ F g td df dr shU
  let ρ := S (Chess.DC.pats DK (qs df dr)) fun q => rT q.ty
  let eb := EwB F R df dr eB; let ep := EwV DK F R df dr
  let C := cfg8 φ.X; let C' := cfg ψ.X
  let ok := c0 (`Chess.C7 ++ Name.mkSimple φ.X ++ `OK)
  let nam := s!"s8_{F}{R}_{df}{dr}"
  let gE := c0 ``Chess.R8.gX; let gB := c0 ``Chess.R8.gXB
  let tm := ktyp F R
  let T := mkAppN (c0 ``Tab2) #[lit C.lo, lit C.hi, gE, gB, c0 C.c]
  let tb ← apN ``Tab2.at [(`lo, lit C.lo), (`hi, lit C.hi), (`L, gE), (`LB, gB), (`c, c0 C.c), (`tm, lit tm), (`td, lit td)] [.bvar 2, rflB]
  let okT := c0 (`Chess.C7 ++ Name.mkSimple ψ.X ++ `OK)
  let r := fun (ψ : Fam) (i : Nat) => Expr.app (e7 s!"{ψ.nm}_{df}{dr}_x") (.bvar i)
  let F1 := mkApp3 (c0 ``facL) gE (lit g) (lit td); let F2 := mkApp3 (c0 ``facL) gB (lit g) (lit td)
  let hyp := fun (e i : Name) => mkApp3 (c0 (if td < 3 then e else i)) (lit tm) (lit td) rflB
  let hU := hyp ``Chess.R8.uE ``Chess.R8.uI
  let com := [(`DK, lit DK), (`F, lit F), (`R, lit R), (`df, lit df), (`dr, lit dr), (`z, lit z), (`e, lit eB), (`K, lit 112), (`ρ, lit ρ), (`Fa, F1), (`B, F2),
    (`φu, ph8U.e g td), (`c, c0 C.c), (`c', c0 C'.c), (`J, lnE J), (`D, e7 s!"Av{df}{dr}_D"), (`T, e7 s!"Av{df}{dr}_T"), (`au, auF8 df dr), (`au', auF df dr), (`X, lit x), (`U, lit u)]
  let add := fun (v : Nat) (pf : Expr) => do
    let ty := mkApp3 (mkConst ``Chess.Count.CardLE [0]) (c0 ``Board) (mkAppN (c0 ``PosP) #[lit DK, lit F, lit R, lit df, lit dr]) (lit v)
    addT (c7 nam) (.forallE `T T (.forallE `M ok (.forallE `M' okT ty .default) .default) .default) (.lam `T T (.lam `M ok (.lam `M' okT pf .default) .default) .default)
  if big then
    let den := 1600 * 2 ^ 20 * 2 ^ 112 * z * ep * eb
    let v := cdiv (16 * z * eb * x + 6 * z ^ 2 * ep * (ρ * u)) den
    let pf ← apN ``V2_pair (com ++ [(`v, lit v)])
      [tb, mkApp3 (c0 ``Chess.R8.gX_le) (lit tm) (lit td) (mkApp3 (c0 ``Nat.le_of_ble_eq_true) (lit (td + 1)) (lit 6) rflB), hU,
        e7 s!"Av{df}{dr}_ok", e7 s!"Av{df}{dr}_pr", e7 s!"Au{df}{dr}_ok", r φ 1, r ψ 0, e7 s!"Av{df}{dr}_rho", rflB, rflB]
    add v pf
    logT s!"{nam} {v} larger factor for all shapes; old term {1000000 * 6 * z * ep * (ρ * u) / (16 * eb * x)} ppm, z {z}" 0
    return v
  else
    let (p, q) := pqX
    let ψ3 := fun (X : Bool) => famC8 DK F R td df dr p q X (bestAuto DK df dr)
    let run := fun (X : Bool) => do famPair (ψ3 X) F g td df dr ((Array.replicate 9 none).set! 8 (some (← topVcF (ψ3 X) g td ((ψ3 X).flE 100 0))))
    let yT ← run true
    let yF ← run false
    let den := 1600 * 2 ^ 20 * 2 ^ 112 * p * z * ep * eb
    let v := cdiv (16 * p * z * eb * x + 16 * q * z * ep * yT + 16 * q * z * ep * yF + 6 * p * z ^ 2 * ep * (ρ * u)) den
    let pf ← apN ``V3_pair (com ++ [(`v, lit v), (`p, lit p), (`q, lit q), (`φy, ph8Y.e g td), (`YT, lit yT), (`YF, lit yF)])
      [tb, hyp ``Chess.R8.yE ``Chess.R8.yI, hU, e7 s!"Av{df}{dr}_ok", e7 s!"Av{df}{dr}_pr", e7 s!"Au{df}{dr}_ok", r φ 1, r (ψ3 true) 0, r (ψ3 false) 0, r ψ 0, e7 s!"Av{df}{dr}_rho", rflB, rflB]
    add v pf
    logT s!"{nam} {v} surplus {1000000 * q * ep * (yT + yF) / (p * eb * x)} ppm, {p}/{q}; old term {1000000 * 6 * z * ep * (ρ * u) / (16 * eb * x)} ppm, z {z}" 0
    return v

/-- Squares of `D`'s king (`8 df + dr`) of one type for one square of `M`'s king. -/
def addSq8 (DK F R : Nat) (kds : List Nat) : CommandElabM Unit := do
  let g := grp6 (ktyp F R)
  let some i0 := kds.head? | return
  let td := ktyp (i0 / 8) (i0 % 8)
  let z ← bestZ [2, 3, 4, 6] (famB2 F R td) (fun z => (z, 1)) g td (i0 / 8) (i0 % 8)
  let lo := kds.foldl (fun a i => min a (min 8 (i / 8 + DK + 1))) 8
  let shU ← famShared (famU8 DK F R td z) g td lo
  for i in kds do
    let df := i / 8; let dr := i % 8
    if ktyp df dr != td then throwError "types"
    unless adjK F R df dr do
      let some (_, af) := best8 DK df dr | throwError "no automaton"
      discard <| addS8 DK F R td df dr z af shU

elab "r8_top " g:num t:num : command => addTop8 g.getNat t.getNat
elab "r8_au " a:num b:num : command => addAu8 4 a.getNat b.getNat
elab "r8_s2 " f:num r:num ks:num+ : command => addSq8 4 f.getNat r.getNat (ks.toList.map (·.getNat))

end Chess.R7.V.Gen
