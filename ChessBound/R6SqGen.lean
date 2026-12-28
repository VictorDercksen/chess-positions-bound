import ChessBound.R6Gen
/-!
# Programs that write the evaluation of the compressed machine

As `R5SqGen`; the certificate `rel8` (module `R6CertAll`) must be in scope for the pairs.
-/

namespace Chess.R6.Gen
open Lean Elab Command Meta Chess Chess.R5 Chess.R6 Chess.R5.Gen

/-- The tables of file `d`: `SF{d}` for files without a special cell, `SF{d}_{J}` with a special cell after `J` cells. -/
def addStF (d : Nat) : CommandElabM Unit := do
  let m ← md
  let t0 ← IO.monoMsNow
  let c := cntL m d; let c' := cntL m (d+1); let n := depth c; let n' := depth c'
  let rows := e6 s!"Bt{d}"
  let p := natLam `t (mkAppN (c0 ``szB) #[lit n', lit m.sb, lit c', e6 s!"Br{d+1}",
    mkApp4 (c0 ``P.get) natT (lit n) (e6 s!"Br{d}") (.bvar 0), mkApp4 (c0 ``P.get) brT (lit n) rows (.bvar 0)])
  belowE6 s!"szF{d}" p c 64
  logT s!"table {d}, sizes" t0
  for J in List.range 7 do
    let sp := J < 6
    let (J, u) := if sp then (J, 5 - J) else (0, 0)
    let a := arity sp J u
    let nam := if sp then s!"SF{d}_{J}" else s!"SF{d}"
    let V := Expr.bvar 0; let s := Expr.bvar 1; let F := Expr.bvar 2
    let bs := [(`F, curT a), (`s, natT), (`V, pT natT n')]
    let g := (Array.range c').map fun t => pth n' t V
    let p2 := mkApp2 (c0 ``Nat.sub) (mkApp2 (c0 ``Nat.pow) (lit 2) s) (lit 1)
    let hi := mul (lit (repN 320)) (mkApp2 (c0 ``Nat.sub) (mkApp2 (c0 ``Nat.pow) (lit 2) (mkApp2 (c0 ``Nat.sub) (lit 176) s)) (lit 1))
    let rp := (Array.range 40).map fun r => mul (lit (repN (8 * r))) p2
    let hb := mul (lit (repN 320)) (lit (2 ^ (176 - m.sb) - 1))
    let rb := (Array.range 40).map fun r => mul (lit (repN (8 * r))) (lit (2 ^ m.sb - 1))
    let τs := List.range 7 ++ if sp then (posX J u).map fun x => xt x.1 x.2 else []
    let leaf := fun (i : Nat) =>
      let r := m.rr[d]![i]!
      let ar := (Array.range 10).map fun τ => land (shr (R5.Gen.add (smE g m.fn[d]![i]![τ]!) rb[r]!) (lit m.sb)) hb
      land (shr (R5.Gen.add (mkAppN F (τs.map fun τ => ar[τ]!).toArray) rp[r]!) s) hi
    addE (c6 nam) (foralls bs (pT natT n)) (lams bs (treeE natT leaf (leaf 0) c n 0 1))
    let ag := fun (V : Expr) (n' : Array Expr) => #[lit m.sb, lit a, F, s, boolE sp, lit J, lit u] ++ n' ++ #[V]
    let f := mkAppN (c0 ``leafR) (ag V #[lit n'])
    let x := mkApp3 (e6 nam) F s V
    mapEq (nam ++ "_e") bs brT c n x f rows
    let f' := Expr.app (mkConst ``leaf6 []) (lit m.sb) |> fun e => mkAppN e #[lit a, F, s, boolE sp, lit J, lit u, lit n', V]
    let pf ← apN ``map6_Q [(`sb, lit m.sb), (`a, lit a), (`F, F), (`s, s), (`sp, boolE sp), (`J, lit J), (`u, lit u), (`n, lit n'), (`k, lit n),
      (`V, V), (`R, rows), (`x, x), (`f, f)]
      [.lam `R brT (mkAppN (c0 ``leafR_eq) ((ag V #[lit n']).map (·.liftLooseBVars 0 1) ++ #[.bvar 0])) .default, mkApp3 (e6 (nam ++ "_e")) F s V]
    addT (c6 (nam ++ "_eq")) (foralls bs (eqE (pT natT n) x (mkAppN (c0 ``P.map) #[brT, natT, f', lit n, rows]))) (lams bs pf)
    let hB := natLam `t (rfE (.forallE `τ natT lt2T .default) (mkApp2 (e6 "BM") (lit d) (.bvar 0)))
    let ok ← apN ``StepF.of [(`n, lit n), (`n', lit n'), (`B, e6 "BM"), (`sb, lit m.sb), (`d, lit d), (`a, lit a), (`sp, boolE sp), (`J, lit J),
      (`u, lit u), (`m, lit c), (`m', lit c'), (`rr, e6 s!"Br{d}"), (`rr', e6 s!"Br{d+1}"), (`St, e6 nam), (`rows, rows)]
      [rflB, hB, e6 s!"szF{d}", e6 (nam ++ "_eq")]
    addT (c6 (nam ++ "_ok")) (mkAppN (c0 ``StepF) #[lit n, lit n', e6 "BM", lit m.sb, lit d, lit a, boolE sp, lit J, lit u, lit c, lit c',
      e6 s!"Br{d}", e6 s!"Br{d+1}", e6 nam]) ok
  logT s!"table {d}" t0

/-! ## Squares -/

/-- One step with numbers. -/
def stepF (m : MD) (d : Nat) (x : FD) (V : Array Nat) : Array Nat :=
  let hi := repN 320 * (2 ^ (176 - x.s) - 1)
  let hb := repN 320 * (2 ^ (176 - m.sb) - 1)
  let rp := (Array.range 40).map fun r => repN (8 * r) * (2 ^ x.s - 1)
  let rb := (Array.range 40).map fun r => repN (8 * r) * (2 ^ m.sb - 1)
  m.fn[d]!.mapIdx fun i f =>
    let r := m.rr[d]![i]!
    let ar := f.map fun l => ((l.foldl (fun s y => s + y.1 * V[y.2]!) 0 + rb[r]!) >>> m.sb) &&& hb
    let l := List.range 7 ++ if x.sp then (posX x.J x.u).map fun y => xt y.1 y.2 else []
    ((fileN MN x.kg x.cs x.u (l.map fun τ => ar[τ]!).toArray + rp[r]!) >>> x.s) &&& hi

def addFn6 (name : String) (F R df dr d : Nat) : CommandElabM Stp := do
  let st ← addFn name F R df dr d
  let S := if st.x.sp then s!"SF{d}_{st.x.J}" else s!"SF{d}"
  return { st with St := e6 S, ok := e6 (S ++ "_ok") }

/-- Vector and proof after a step, `k` files are done. -/
def stepE6 (m : MD) (fl : Expr) (st : Stp) (k : Nat) (V h e : Expr) : Expr × Expr × Expr :=
  let x := st.x
  let V' := mkApp3 st.St st.F (lit x.s) V
  let h' := mkAppN st.ok #[lit k, e6 "topF", fl, V, e, nmE "MM", boolE x.kg, st.cs, st.F, lit x.s,
    rfE natT (lit st.d), h, nmE "MM_ok", rfE fcT (mkApp4 (mkConst ``Prod.mk [0, 0]) (c0 ``Bool) (lT (c0 ``Cell)) (boolE x.kg) st.cs),
    st.hF, rflB]
  (V', h', mulP e (m.sb + x.s))

def HCe (fl : Expr) (k : Nat) : Expr := mkApp4 (c0 ``HC) (e6 "BM") (e6 "topF") fl (lit k)

/-- Files `7, ..., 3` without `D`'s king; the vectors are stored. -/
def addM6 (F R lo : Nat) : CommandElabM (Array (Array Nat × Nat)) := do
  let m ← md
  let t0 ← IO.monoMsNow
  let fl := flE F R 100 0
  let pkV := fun (v : Array Nat) => (List.range 31).foldl (fun s n =>
    if v[n]! == 0 then s else s + (v[n]! <<< m.sig[n]! * repN 8) <<< (1408 * n)) 0
  let mut V := m.top.map pkV
  let mut e := 1
  let mut out : Array (Array Nat × Nat) := Array.replicate 9 (#[], 0)
  for k in List.range (8 - lo) do
    let d := 7 - k
    let st ← addFn6 s!"Gm{F}{R}_{d}" F R 100 0 d
    let (Vn, hn) := if k == 0 then (e6 "V8C", e6 "V8C_ok") else (e6 s!"Vm{F}{R}_{d+1}", e6 s!"Vm{F}{R}_{d+1}_ok")
    let (V', h', e') := stepE6 m fl st k Vn hn (lit e)
    V := stepF m d st.x V; e := e * 2 ^ (m.sb + st.x.s)
    let c := cntL m d; let n := depth c
    let nam := s!"Vm{F}{R}_{d}"
    addE (c6 nam) (pT natT n) (treeE natT (fun i => lit V[i]!) (lit V[0]!) c n 0 1)
    addT (c6 (nam ++ "_c")) (isTrue (mkApp3 (c0 ``eqP) (lit n) V' (e6 nam))) rflB
    let pf ← apN ``VecF.eq [(`n, lit n), (`m, lit c), (`rr, e6 s!"Br{d}"), (`V, V'), (`V', e6 nam), (`H, HCe fl (k + 1)), (`e, e'), (`e', lit e)]
      [h', mkApp4 (c0 ``eqP_eq) (lit n) V' (e6 nam) (e6 (nam ++ "_c")), rflB]
    addT (c6 (nam ++ "_ok")) (mkAppN (c0 ``VecF) #[lit n, lit c, e6 s!"Br{d}", e6 nam, HCe fl (k + 1), lit e]) pf
    out := out.set! d (V, e)
    logT s!"square {F}{R}, file {d}, checked" t0
  return out

/-- One pair; returns the bound. Tests: `bad = 1` lowers the value by 1, `bad = 2` the bound by 1; the kernel must refuse. -/
def addPair6 (F R df dr : Nat) (Vs : Array (Array Nat × Nat)) (bad : Nat := 0) (val : Option Nat := none) : CommandElabM Nat := do
  let m ← md
  let t0 ← IO.monoMsNow
  let fl := flE F R df dr
  let b := df + 3
  let (V0, e0) := Vs[b]!
  let mut V := V0
  let mut ev := e0
  let mut Vx := e6 s!"Vm{F}{R}_{b}"
  let mut ex := lit e0
  let cb := cntL m b
  let mut h ← apN ``VecF.congr [(`n, lit (depth cb)), (`B, e6 "BM"), (`top, e6 "topF"), (`m, lit cb), (`rr, e6 s!"Br{b}"), (`V, Vx),
    (`fl, flE F R 100 0), (`fl', fl), (`k, lit (8 - b)), (`e, ex)] [e6 s!"Vm{F}{R}_{b}_ok", rflB]
  let sfx := if bad == 0 then "" else s!"b{bad}"
  for j in List.range b do
    let d := b - 1 - j
    let st ← addFn6 s!"Gd{F}{R}_{df}{dr}{sfx}_{d}" F R df dr d
    let (V', h', e') := stepE6 m fl st (8 - b + j) Vx h ex
    if val.isNone then V := stepF m d st.x V
    ev := ev * 2 ^ (m.sb + st.x.s)
    Vx := V'; h := h'; ex := e'
  let v := val.getD (dsN V[0]!) - (if bad == 1 then 1 else 0)
  let E := 2 ^ (7 * m.sb + m.ua); let E' := 2 ^ m.f1
  let q := E * 2 ^ 24 * Ew F R df dr
  let c := (E' * ev * v + q - 1) / q - (if bad == 2 then 1 else 0)
  let nam := s!"pr{F}{R}_{df}{dr}{sfx}"
  addT (c6 (nam ++ "_v")) (isTrue (mkApp2 (c0 ``Nat.beq) (mkApp (c0 ``dsum) Vx) (lit v))) rflB
  let J := min R 5
  let pf ← apN ``PairLE.of6 [(`B, e6 "BM"), (`top, e6 "topF"), (`T, nmE "Tb0"), (`E, lit E), (`E', lit E'), (`F, lit F), (`R, lit R),
    (`df, lit df), (`dr, lit dr), (`e, ex), (`v, lit v), (`c, lit c), (`m, lit 1), (`rr, e6 "Br0"), (`V, Vx), (`J, lit J), (`u, lit (5 - J))]
    [e6 "rel8", rflB, h, rflB, rflB, rflB, rflB, e6 (nam ++ "_v"), rflB, rflB]
  addT (c6 nam) (mkAppN (c0 ``PairLE) #[lit F, lit R, lit df, lit dr, lit c]) pf
  logT s!"pair {F}{R} {df}{dr}, value {v}, bound {c}, checked" t0
  return c

/-- `vals`: values of the 32 pairs (0 for kings beside each other), computed by a program outside of Lean. -/
def addSquare6 (F R : Nat) (vals : Array Nat) : CommandElabM Unit := do
  let Vs ← addM6 F R 3
  let mut cs : Array Nat := #[]
  for df in List.range 4 do
    for dr in List.range 8 do
      if adjK F R df dr then cs := cs.push 0
      else cs := cs.push (← addPair6 F R df dr Vs 0 vals[8 * df + dr]?)
  let csE := listE natT (cs.map lit).toList
  addE (c6 s!"cs{F}{R}") (lT natT) csE
  let adj := fun (df dr : Nat) => isTrue (mkApp4 (c0 ``adjK) (lit F) (lit R) (lit df) (lit dr))
  let prs := (Array.range 32).map fun i =>
    let df := i / 8; let dr := i % 8
    let p := mkAppN (c0 ``PairLE) #[lit F, lit R, lit df, lit dr, lit cs[i]!]
    if adjK F R df dr then mkApp3 (c0 ``Or.inl) (adj df dr) p rflB
    else mkApp3 (c0 ``Or.inr) (adj df dr) p (e6 s!"pr{F}{R}_{df}{dr}")
  addT (c6 s!"sq{F}{R}") (mkApp3 (c0 ``SqLE) (lit F) (lit R) (e6 s!"cs{F}{R}"))
    (mkAppN (c0 ``SqLE.of) (#[lit F, lit R, e6 s!"cs{F}{R}"] ++ prs))

elab "r6_stf " d:num : command => addStF d.getNat
elab "r6_square " f:num r:num v:num* : command => addSquare6 f.getNat r.getNat (v.map (·.getNat))
/-- Test: files 7 to 3 and one pair. -/
elab "r6_pair " f:num r:num df:num dr:num bad:num : command => do
  let Vs ← addM6 f.getNat r.getNat (df.getNat + 3)
  discard <| addPair6 f.getNat r.getNat df.getNat dr.getNat Vs bad.getNat

end Chess.R6.Gen
