import ChessBound.R7PairGen
import ChessBound.R7Pat
/-!
# Programs that write the evaluation of pairs of kings, two checkers of a pattern

One run for all patterns of a king's square. Right of a cut the state is the part of the pattern still to come, left of it the part that has
been seen. States are kept in blocks of eight. Nothing here is trusted.
-/

namespace Chess.R7.Gen
open Lean Elab Command Meta Chess Chess.R5 Chess.R6 Chess.R7 Chess.R5.Gen Chess.R6.Gen

/-- A block: states before the file, inner states, states behind the file in the slots. -/
structure Bk where
  Lo : List (Option Nat)
  T : List Nat
  src : List Nat
  deriving Inhabited

structure AF where
  A : Au
  bs : Array Bk
  deriving Inhabited

def idx (l : Array (List (List Nat))) (x : List (List Nat)) : Nat := (l.idxOf? x).getD 0
def uniq (l : List (List (List Nat))) : Array (List (List Nat)) := l.foldl (fun a x => if a.contains x then a else a.push x) #[]

/-- The automaton with the cut `c ≥ 1`. -/
def auto (P : List (Nat × DC.Pat)) (K : Sq) (c : Nat) : Array AF := Id.run do
  let ps := P.toArray.map fun x => (x.1, (List.range 8).map fun f => (List.range 8).map fun r => codeQ K x.2 f r)
  let R := (Array.range 9).map fun f => uniq (ps.toList.map fun p => p.2.drop f)
  let L := (Array.range 9).map fun f => uniq (ps.toList.map fun p => p.2.take f)
  let mut out : Array AF := Array.replicate 8 default
  -- right of the cut
  for f in List.range 8 do
    if f ≥ c then
      let st := R[f]!
      let nx := st.map fun x => idx R[f+1]! (x.drop 1)
      let n := st.size
      let bs := (Array.range ((n + 7) / 8)).map fun b =>
        let js := (List.range 8).map fun i => if 8 * b + i < n then some (8 * b + i) else none
        let T := js.filterMap id
        ({ Lo := js, T, src := (T.map fun j => nx[j]!).eraseDups } : Bk)
      out := out.set! f { A := { cd := st.toList.map (·.headD []), inn := (List.range n).map fun j => [j], out := nx.toList.map some, mx := [] }, bs }
  -- left of the cut: numbers of the parts of the classes before file f
  let mut parts : Array (Array (List (Nat × List Nat))) := Array.replicate 9 #[]
  for f in List.range c do
    let ch := L[f]!.map fun x => (List.range L[f+1]!.size).filter fun s => (L[f+1]![s]!).take f == x
    let mut bl : Array (List (Nat × List Nat)) := #[]   -- blocks: (class, children)
    for i in List.range ch.size do
      let mut l := ch[i]!
      while !l.isEmpty do
        let x := l.take 8
        l := l.drop 8
        match bl.findIdx? fun b => b.length < 8 && (b.map (·.2.length)).sum + x.length ≤ 8 with
        | some b => bl := bl.modify b (· ++ [(i, x)])
        | none => bl := bl.push [(i, x)]
    let mut pr : Array (List (Nat × List Nat)) := Array.replicate ch.size []
    for b in List.range bl.size do
      for (y, i) in bl[b]!.zipIdx do
        pr := pr.modify y.1 (· ++ [(8 * b + i, y.2)])
    parts := parts.set! f pr
  for f in List.range c do
    let n := L[f+1]!.size
    let pr := parts[f]!
    let all := pr.toList.flatten
    let N := all.foldl (fun m x => max m (x.1 + 1)) 0
    let inn := (List.range N).map fun j => (all.lookup j).getD []
    let (outs, mx) : Array Nat × List (List (Nat × Nat)) :=
      if f + 1 == c then
        (Array.range n, (List.range n).map fun s =>
          ps.foldl (fun (l : List (Nat × Nat)) p => if p.2.take c == L[c]![s]! then
              let j := idx R[c]! (p.2.drop c)
              if l.any (·.2 == j) then l.map fun y => if y.2 == j then (y.1 + p.1, j) else y else l ++ [(p.1, j)]
            else l) [])
      else
        let q := parts[f+1]!
        if q.all (·.length == 1) then (q.map fun l => (l.headD (0, [])).1, [])
        else (Array.range n, q.toList.map fun l => l.map fun y => (1, y.1))
    let nb := (N + 7) / 8
    let bs := (Array.range nb).map fun b =>
      let Lo := (List.range 8).map fun i => if (all.lookup (8 * b + i)).isSome then some (8 * b + i) else none
      let T := (Lo.filterMap id).flatMap fun j => (all.lookup j).getD []
      ({ Lo, T, src := (T.map fun s => outs[s]!).eraseDups } : Bk)
    out := out.set! f { A := { cd := (L[f+1]!.toList.map fun x => (x.drop f).headD []), inn, out := outs.toList.map some, mx }, bs }
  return out

/-- Number of evaluations of a file. -/
def autoCost (a : Array AF) : Nat := a.foldl (fun s x => s + x.A.cd.length) 0

def bestAuto (DK df dr : Nat) : Array AF :=
  let P := patL DK df dr
  let l := (List.range 7).map fun c => auto P (sqK df dr) (c + 1)
  l.foldl (fun a b => if autoCost b < autoCost a then b else a) (l.headD #[])

def auE (a : Au) : Expr :=
  mkApp4 (c0 ``Au.mk) (listE (lT natT) (a.cd.map lnE)) (listE (lT natT) (a.inn.map lnE)) (listE optT (a.out.map optE)) (listE lt2T (a.mx.map lpE))

/-- The automaton of a king's square as a constant. -/
def addAuto (DK df dr : Nat) : CommandElabM (Array AF) := do
  let a := bestAuto DK df dr
  addE (c7 s!"Au{df}{dr}") (lT (c0 ``Au)) (listE (c0 ``Au) (a.toList.map fun x => auE x.A))
  return a

/-! ## Steps -/

structure Vb where
  Qs : List Expr
  h : Expr
  L : List Nat
  e : Expr
  en : Nat
  V : Array (Array Nat)
  k : Nat
  δ : Nat := 0

def ptrT (n : Nat) : Expr := pT p3T n
def qsE (n : Nat) (l : List Expr) : Expr := listE (ptrT n) l
def p3 (i : Nat) : Expr := .lam `y p3T (pth 3 i (.bvar 0)) .default

/-- One step with numbers for all states of a file: `V[t][j]` are the values of the combinations. No rounding at the end. -/
def stepNB (m : M7) (d : Nat) (f : Fr) (L : List Nat) (V : Array (Array Nat)) (N : Nat) : IO (Array (Array Nat)) := do
  let mk ← mskRef.get
  let rb := rp m.sb; let hb := rh m.sb
  let nj := (V[0]!).size
  return m.fn[d]!.map fun fn =>
    let A := (Array.range nj).map fun j => fn.map fun l => ((l.foldl (fun s y => s + y.1 * V[y.2]![j]!) 0 + rb) >>> m.sb) &&& hb
    let r := runF opsN mk f (fun τ j => A[j]![τ]!) L
    (L.zip r).foldl (fun a x => a.set! x.1 x.2) (Array.replicate N 0)

def mixN (s : Nat) (mx : List (List (Nat × Nat))) (V : Array (Array Nat)) : Array (Array Nat) :=
  let ps := rp s; let hs := rh s
  V.map fun v => (mx.map fun l => ((l.foldl (fun a y => a + y.1 * v[y.2]!) 0 + ps) >>> s) &&& hs).toArray

def rndA (s : Nat) (V : Array (Array Nat)) : Array (Array Nat) :=
  let ps := rp s; let hs := rh s
  V.map fun v => v.map fun x => ((x + ps) >>> s) &&& hs

/-- Bits of the largest digit. -/
def maxBits (V : Array (Array Nat)) : Nat :=
  let o := V.foldl (fun a v => v.foldl (· ||| ·) a) 0
  (List.range 224).foldl (fun a i => max a (let x := (o >>> (200 * i)) % 2 ^ 200; if x == 0 then 0 else Nat.log2 x + 1)) 0

/-- Declares a function for combinations with its proof. -/
def addX (nam : String) (s : Nat) (mx : List (List (Nat × Nat))) (Lo : List (Option Nat)) : CommandElabM Unit := do
  let argT := pT p3T 3
  let vs := #[`ad, `ml, `sr, `ld].map fun n => Expr.fvar ⟨n⟩
  let x := Expr.fvar ⟨`x⟩
  let ent := fun (j : Nat) => pth 3 (j % 8) (pth 3 (j / 8) x)
  let tab := (Array.range 64).map ent
  let body := fun (o : Ops Expr) => mk8E natT ((Array.range 8).map fun i => match Lo.getD i none with
    | some j =>
      let tm := fun (y : Nat × Nat) => if y.1 == 1 then tab[y.2]! else o.ml (lit y.1) tab[y.2]!
      rnd1 o s (match mx.getD j [] with | [] => lit 0 | y :: l => l.foldl (fun a y => o.ad a (tm y)) (tm y))
    | none => lit 0)
  let oV := opsE #[vs[0]!, vs[1]!, vs[2]!, vs[2]!, vs[3]!]
  let bV := body oV
  let bin := Expr.forallE `a natT (.forallE `b natT natT .default) .default
  let mxE := listE lt2T (mx.map lpE); let loE := listE optT (Lo.map optE)
  let rhs := mkAppN (c0 ``MG) (vs ++ #[lit s, mxE, x, loE])
  let close := fun (all : Bool) (e : Expr) => (e.abstract (vs.push x)) |> fun e =>
    [(`ad, bin), (`ml, bin), (`sr, bin), (`ld, bin), (`x, argT)].foldr (fun (n, t) e => if all then Expr.forallE n t e .default else .lam n t e .default) e
  addT (c7 (nam ++ "_eqV")) (close true (eqE p3T bV rhs)) (close false (rfE p3T bV))
  let bC := (body (opsE opsC)).abstract #[x]
  addE (c7 nam) (.forallE `x argT p3T .default) (.lam `x argT bC .default)
  let pf := .lam `x argT (mkAppN (e7 (nam ++ "_eqV")) #[opsC[0]!, opsC[1]!, opsC[2]!, opsC[4]!, .bvar 0]) .default
  addT (c7 (nam ++ "_ok")) (mkAppN (c0 ``XOK) #[lit s, mxE, loE, e7 nam]) (mkAppN (c0 ``XOK.of) #[lit s, mxE, loE, e7 nam, pf])

def bits (n : Nat) : Nat := if n ≤ 1 then 0 else Nat.log2 (n - 1) + 1

/-- Joins the blocks: `VecS m (L1 ++ ...) V H e`. -/
def joinE (p m : Expr) (V H e : Expr) (l : List (List Nat × Expr)) : CommandElabM (List Nat × Expr) := do
  match l with
  | [] => throwError "no block"
  | x :: l =>
    let mut L := x.1; let mut h := x.2; let mut Le := lnE x.1
    for y in l do
      let L' := L ++ y.1
      h ← apN ``VecS.append [(`p, p), (`m, m), (`e, e), (`L1, Le), (`L2, lnE y.1), (`V, V), (`H, H)] [h, y.2]
      L := L'; Le := mkApp6 (mkConst ``HAppend.hAppend [0, 0, 0]) (lT natT) (lT natT) (lT natT)
        (mkApp2 (mkConst ``instHAppendOfAppend [0]) (lT natT) (mkApp (mkConst ``List.instAppend [0]) natT)) Le (lnE y.1)
    return (L, h)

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
  let W ← stepNB m d f L0 V (8 * af.bs.size)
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
    addG gN f (e7 fN) s (fun j => sg.getD j 0) σE B.Lo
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
  let V' := rndA s W
  return Vb.mk Qn h1 L1 e' (en * 2 ^ (m.sb + s)) V' (v.k + 1) δ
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
def storeB (X nam : String) (topE flE : Expr) (v : Vb) : CommandElabM Vb := do
  let m ← m7 X
  let d := 8 - v.k
  let c := cnt7 m d; let n := depth c
  let mut Qn : List Expr := []
  let nb := v.Qs.length
  let lv := packLeaves (v.V.flatMap fun x => (Array.range (8 * nb)).map fun j => x.getD j 0)
  for b in List.range nb do
    let l3 := fun (i : Nat) => mk8E natT ((Array.range 8).map fun j => lv[8 * nb * i + 8 * b + j]!)
    addE (c7 s!"{nam}_{b}") (ptrT n) (treeE p3T l3 (l3 0) c n 0 1)
    Qn := Qn ++ [e7 s!"{nam}_{b}"]
    addT (c7 s!"{nam}_{b}_c") (isTrue (mkApp3 (c0 ``Chess.R7.eq8) (lit n) v.Qs[b]! (e7 s!"{nam}_{b}"))) rflB
  let mut pf := mkApp (c0 ``Qs_nil) (lit n)
  for i in List.range v.Qs.length do
    let b := v.Qs.length - 1 - i
    pf := mkAppN (c0 ``Qs_cons) #[lit n, v.Qs[b]!, Qn[b]!, qsE n (v.Qs.drop (b + 1)), qsE n (Qn.drop (b + 1)), e7 s!"{nam}_{b}_c", pf]
  let H := hcE X topE flE v.k
  let h ← apN ``VecP.eqs [(`p, mkApp2 (c0 ``Nat.add) (c0 ``Pb7) (lit v.δ)), (`n, lit n), (`m, lit c), (`L, lnE v.L), (`Qs, qsE n v.Qs), (`Qs', qsE n Qn), (`H, H), (`e, v.e), (`e', lit v.en)] [v.h, pf, rflB, rflB, rflB]
  addT (c7 (nam ++ "_ok")) (mkAppN (c0 ``VecS) #[lit c, lnE v.L, mkApp2 (c0 ``VB) (lit n) (qsE n Qn), H, lit v.en]) h
  return { v with Qs := Qn, h := e7 (nam ++ "_ok"), e := lit v.en, δ := 0 }

/-- Test: one pair, all files. -/
def addPairP (DK F R df dr bad lim : Nat) : CommandElabM Unit := do
  let t0 ← IO.monoMsNow
  let td := ktyp df dr; let g := grp6 (ktyp F R); let X := machOf td
  let m ← m7 X
  let au ← addAuto DK df dr
  logT s!"automaton, {autoCost au} evaluations, blocks {au.map (·.bs.size)}" t0
  let nam := s!"P{F}{R}_{df}{dr}"
  let topE := mkApp2 (c0 ``topG) (lit (depth m.top.size)) (e7 s!"mtop{g}{td}T")
  let auC := e7 s!"Au{df}{dr}"
  let flE := Expr.lam `d natT (mkAppN (c0 ``fileP) #[lit F, lit R, lit df, lit dr, .bvar 0,
    mkApp4 (mkConst ``List.getD [0]) (c0 ``Au) auC (.bvar 0) (c0 ``Chess.R7.instInhabitedAu.default)]) .default
  let c := m.top.size; let n := depth c
  let nm := s!"mtop{g}{td}"
  let h0 ← apN ``VecS.top [(`n, lit n), (`m, lit c), (`B, e7 s!"{X}_BM"), (`fl, flE), (`T, e7 (nm ++ "T")), (`Q, e7 (nm ++ "V"))] [e7 (nm ++ "_c")]
  let h1 ← apN ``VecS.toB [(`n, lit n), (`m, lit c), (`e, lit 1), (`Q, e7 (nm ++ "V")), (`H, hcE X topE flE 0)] [h0]
  let V0 := (topV m g td true).map fun v => #[packV v] ++ Array.replicate 7 0
  let mut v : Vb := Vb.mk [e7 (nm ++ "V")] h1 [0] (lit 1) 1 V0 0 0
  let mut acc := 0
  for k in List.range 8 do
    let d := 7 - k
    let low := d ≥ 2 && acc + au[d]!.A.cd.length ≥ lim
    v ← stepP X nam (fileP F R df dr d au[d]!.A) flE topE au[d]! v low
    logT s!"pair {F}{R} {df}{dr}, file {d}, states {v.L.length}, evaluations {au[d]!.A.cd.length}" t0
    acc := acc + au[d]!.A.cd.length
    if low then
      acc := 0
      v ← storeB X s!"{nam}_V{d}" topE flE v
      logT s!"stored" t0
  let val := dsN7 v.V[0]![0]! - (if bad == 1 then 1 else 0)
  let c := cnt7 m 0
  let x := mkApp (c0 ``dsum7) (mkApp4 (c0 ``VB) (lit (depth c)) (qsE (depth c) v.Qs) (lit 0) (lit 0))
  addT (c7 (nam ++ "_v")) (isTrue (mkApp2 (c0 ``Nat.beq) x (lit val))) rflB
  -- the bound for the sum over all lines of `M`'s king
  let f7 ← apN ``VecS.fin [(`p, mkApp2 (c0 ``Nat.add) (c0 ``Pb7) (lit v.δ)), (`m, lit c), (`L, lnE v.L), (`V, mkApp2 (c0 ``VB) (lit (depth c)) (qsE (depth c) v.Qs)),
    (`H, hcE X topE flE 8), (`e, v.e), (`v, lit val), (`j, lit 0)]
    [v.h, .app (mkApp2 (c0 ``Nat.le_of_ble_eq_true) (lit 1) (lit c)) rflB, mkApp3 (mkConst ``List.Mem.head [0]) natT (lit 0) (lnE (v.L.drop 1)),
      mkApp3 (c0 ``Nat.eq_of_beq_eq_true) x (lit val) (e7 (nam ++ "_v"))]
  addI (c7 nam) f7
  logT s!"pair {F}{R} {df}{dr}, value {val}, factor 2^{Nat.log2 v.en}, checked" t0

end Chess.R7.Gen
