import ChessBound.R6ExKv
/-!
# Set `Z`: no officer of `M` attacks `D`'s king, no marked man. Generator (from `R6ExGen`, `R6ExKu`, `R6ExKv` by `research/r7t/gz.py`)

One kind of marked men, the empty one: `tyZ = [([], 1)]`. So the theory for marked men (`side2`, `s2_ex`) is used with an empty list of marks.
-/

namespace Chess.R5.T.Ex
open Count Lean Elab Command
set_option linter.constructorNameAsVariable false
set_option exponentiation.threshold 1000000
set_option maxRecDepth 100000

abbrev tyZ : List (List (List Kind) × Nat) := [([], 1)]
def setZ : SetD := ⟨0, 1, 1, tyZ⟩

/-- The number of `WL` for one class vector. -/
def mkWz (D : SetD) (i : Iv) : Nat := Id.run do
  if i.s > 15 then return 0
  let one := Array.replicate 144 1
  let S := iterM (iterM (iterM (iterM one i.o0 .o true) i.o1 .o false) i.g .g true) i.h .h false
  let fr := frees S (15 - i.s)
  let mut x := 0
  for x0 in [0:fr.size] do for x1 in [0:fr[x0]!.size] do
    let B := fr[x0]![x1]!
    let mut y := 0
    for E in [0:9] do
      if i.s + x0 + x1 + D.μ ≤ E + 7 then
        let mut v := 0
        for (K, r) in D.tys do
          let c := (Count.pi K).foldl (fun a κ => a + cum32 (evM B κ 0 0 0 0) E) 0
          v := max v ((c * D.sc + r - 1) / r)
        y := y + v <<< (40 * E)
    x := x + y <<< (360 * (16 * x0 + x1))
  return x

elab "mkWLz " s:str : command => do
  let D := setZ
  let e := lE (lT (lT (lT natE))) ((List.range 5).map fun a => lE (lT (lT natE)) ((List.range (5 - a)).map fun b => lE (lT natE) ((List.range 5).map fun g =>
    lEt natE ((List.range 9).map fun h => mkRawNatLit (mkWz D ⟨a, b, g, h⟩)))))
  constN (nmS s.getString "WL") e (mkConst ``L4)
  constN (nmS s.getString "tb") (mkApp3 (mkConst ``tbW) (mkConst (nmS s.getString "WL")) (mkRawNatLit D.K) (mkRawNatLit D.μ))
    (← liftTermElabM <| Meta.inferType (mkApp3 (mkConst ``tbW) (mkConst (nmS s.getString "WL")) (mkRawNatLit D.K) (mkRawNatLit D.μ)))

/-- As `mkPs`, but every number is a constant of its own. -/
elab "mkPcz " s:str r:num m:num : command => do
  let D := setZ
  let W ← getWL s.getString
  let C := mkCFa
  for x0 in [0:16] do for x1 in [0:16 - x0] do
    if (16 * x0 + x1) % m.getNat = r.getNat then
      let P := mkP C W D x0 x1
      let base := pN s.getString x0 x1
      let mut l3 : List Expr := []
      for u in [0:P.size] do
        let mut l2 : List Expr := []
        for b0 in [0:P[u]!.size] do
          let mut l1 : List Expr := []
          for b1 in [0:P[u]![b0]!.size] do
            let x := P[u]![b0]![b1]!
            if x = 0 then l1 := l1 ++ [mkRawNatLit 0] else
              let nm := base ++ (.str .anonymous s!"{u}_{b0}_{b1}" : Name)
              constN nm (mkRawNatLit x) natE
              l1 := l1 ++ [mkConst nm]
          l2 := l2 ++ [lE natE l1]
        l3 := l3 ++ [lE (lT natE) l2]
      constN base (lE (lT (lT natE)) l3) l3T
      thmN (base ++ `ok) (eqT (mkAppN (mkConst `Chess.R5.T.Ex.chkPV) #[mkConst (nmS s.getString "WL"), mkRawNatLit D.K, mkRawNatLit D.μ, mkConst `Chess.R5.T.Ex.CF,
        mkConst base, mkRawNatLit x0, mkRawNatLit x1])) rflT

/-- All nodes for `t` officers. -/
elab "mkTxz " s:str T:num t:num : command => do
  let s := s.getString; let t := t.getNat
  let D := setZ
  let keys := (allKeys D.μ)[t]!
  if keys.size = 0 then return
  let B := mkBV
  let P ← getPLc s
  let PLe := mkConst (nmS s "PL")
  let tbE := mkConst (nmS s "tb")
  -- entries without classes at `M`'s king
  let us := keys.map (uTerms B)
  let mut Z : Std.HashMap (Nat × Nat × Nat) Nat := {}
  for u in us do for (_, d0, d1, E) in u do
    if !Z.contains (d0, d1, E) then
      let z := mkT0 P t d0 d1 E
      Z := Z.insert (d0, d1, E) z
      let nm := zN s t d0 d1 E
      constN nm (mkRawNatLit z) natE
      let args := #[mkRawNatLit t, mkRawNatLit d0, mkRawNatLit d1, mkRawNatLit E]
      let pf := mkAppN (mkConst ``zx_ok) (#[tbE, PLe, mkConst (nmS s "PM"), mkConst (nmS s "PL_ok"), mkConst (nmS s "PM_ok")] ++ args ++ #[mkConst nm, rflT])
      thmN (nm ++ `ok) (mkAppN (mkConst ``ZP) (#[tbE] ++ args ++ #[mkConst nm])) pf
  let zero := noneE
  let mut l3 : List (Expr × Expr) := []
  let mut e3 : List Expr := []
  let P0 := mkApp2 (mkConst ``ZP) tbE (mkRawNatLit t)
  for d0 in [0:t+1] do
    let mut l2 : List (Expr × Expr) := []
    let mut e2 : List Expr := []
    for d1 in [0:16 - d0] do
      let mut l1 : List (Expr × Expr) := []
      let mut e1 : List Expr := []
      for E in [0:9] do
        if Z.contains (d0, d1, E) then
          let nm := zN s t d0 d1 E
          e1 := e1 ++ [someE (mkConst nm)]
          l1 := l1 ++ [(mkAppN P0 #[mkRawNatLit d0, mkRawNatLit d1, mkRawNatLit E, mkConst nm], mkConst (nm ++ `ok))]
        else
          e1 := e1 ++ [zero]; l1 := l1 ++ [(mkConst ``True, mkConst ``True.intro)]
      e2 := e2 ++ [lE onT e1]; l2 := l2 ++ [andE l1]
    e3 := e3 ++ [lE (lT onT) e2]; l3 := l3 ++ [andE l2]
  let TZ := nmS s s!"TZ{t}"
  constN TZ (lE (lT (lT onT)) e3) (lT (lT (lT onT)))
  thmN (TZ ++ `ok) (mkApp3 (mkConst ``TZok) tbE (mkRawNatLit t) (mkConst TZ)) (mkApp4 (mkConst ``TZ_of) tbE (mkRawNatLit t) (mkConst TZ) (andE l3).2)
  -- nodes
  for (k, u) in keys.zip us do
    let mut x := 0
    for (b, d0, d1, E) in u do x := x + b * Z.getD (d0, d1, E) 0
    let ch := ((List.range 5).map (k.add D.μ)).toArray
    let ce := ch.map fun | none => mkConst ``Kt.dead | some c => mkConst (c.name s)
    let cp := ch.map fun | none => mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Kt) (mkConst ``Kt.dead) | some c => mkConst (c.name s ++ `ok)
    let un := k.name s ++ `u
    constN un (mkRawNatLit x) natE
    constN (k.name s) (mkAppN (mkConst ``Kt.node) (#[mkConst un] ++ ce)) (mkConst ``Kt)
    let hd := #[mkConst (nmS s "WL"), mkRawNatLit D.K, mkRawNatLit D.μ, T.getNat |> mkRawNatLit]
    let ty := mkAppN (mkConst ``KtOk) #[mkApp (mkConst ``wt) tbE, mkRawNatLit T.getNat, mkConst (k.name s), mkApp2 (mkConst ``Option.some [0]) (mkConst ``Ky) (kyE k)]
    thmN (k.name s ++ `ok) ty (mkAppN (mkConst ``node_ok) (hd ++ #[mkConst un] ++ ce ++ #[mkConst TZ, kyE k, mkConst (TZ ++ `ok), rflT, rflT] ++ cp))

/-- As `mkTx`; for `t > d0 + d1 + 15` (all entries are 0) with `z_ok`. -/
elab "mkTyz " s:str T:num t:num : command => do
  let s := s.getString; let t := t.getNat
  let D := setZ
  let keys := (allKeys D.μ)[t]!
  if keys.size = 0 then return
  let B := mkBV
  let P ← getPLc s
  let PLe := mkConst (nmS s "PL")
  let tbE := mkConst (nmS s "tb")
  -- entries without classes at `M`'s king
  let us := keys.map (uTerms B)
  let mut Z : Std.HashMap (Nat × Nat × Nat) Nat := {}
  for u in us do for (_, d0, d1, E) in u do
    if !Z.contains (d0, d1, E) then
      let z := mkT0 P t d0 d1 E
      Z := Z.insert (d0, d1, E) z
      let nm := zN s t d0 d1 E
      constN nm (mkRawNatLit z) natE
      let args := #[mkRawNatLit t, mkRawNatLit d0, mkRawNatLit d1, mkRawNatLit E]
      let pf := if t ≤ d0 + d1 + 15 then mkAppN (mkConst ``zx_ok) (#[tbE, PLe, mkConst (nmS s "PM"), mkConst (nmS s "PL_ok"), mkConst (nmS s "PM_ok")] ++ args ++ #[mkConst nm, rflT])
        else mkAppN (mkConst ``z_ok) (#[tbE, PLe, mkConst (nmS s "PL_ok")] ++ args ++ #[mkConst nm, rflT])
      thmN (nm ++ `ok) (mkAppN (mkConst ``ZP) (#[tbE] ++ args ++ #[mkConst nm])) pf
  let zero := noneE
  let mut l3 : List (Expr × Expr) := []
  let mut e3 : List Expr := []
  let P0 := mkApp2 (mkConst ``ZP) tbE (mkRawNatLit t)
  for d0 in [0:t+1] do
    let mut l2 : List (Expr × Expr) := []
    let mut e2 : List Expr := []
    for d1 in [0:16 - d0] do
      let mut l1 : List (Expr × Expr) := []
      let mut e1 : List Expr := []
      for E in [0:9] do
        if Z.contains (d0, d1, E) then
          let nm := zN s t d0 d1 E
          e1 := e1 ++ [someE (mkConst nm)]
          l1 := l1 ++ [(mkAppN P0 #[mkRawNatLit d0, mkRawNatLit d1, mkRawNatLit E, mkConst nm], mkConst (nm ++ `ok))]
        else
          e1 := e1 ++ [zero]; l1 := l1 ++ [(mkConst ``True, mkConst ``True.intro)]
      e2 := e2 ++ [lE onT e1]; l2 := l2 ++ [andE l1]
    e3 := e3 ++ [lE (lT onT) e2]; l3 := l3 ++ [andE l2]
  let TZ := nmS s s!"TZ{t}"
  constN TZ (lE (lT (lT onT)) e3) (lT (lT (lT onT)))
  thmN (TZ ++ `ok) (mkApp3 (mkConst ``TZok) tbE (mkRawNatLit t) (mkConst TZ)) (mkApp4 (mkConst ``TZ_of) tbE (mkRawNatLit t) (mkConst TZ) (andE l3).2)
  -- nodes
  for (k, u) in keys.zip us do
    let mut x := 0
    for (b, d0, d1, E) in u do x := x + b * Z.getD (d0, d1, E) 0
    let ch := ((List.range 5).map (k.add D.μ)).toArray
    let ce := ch.map fun | none => mkConst ``Kt.dead | some c => mkConst (c.name s)
    let cp := ch.map fun | none => mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Kt) (mkConst ``Kt.dead) | some c => mkConst (c.name s ++ `ok)
    let un := k.name s ++ `u
    constN un (mkRawNatLit x) natE
    constN (k.name s) (mkAppN (mkConst ``Kt.node) (#[mkConst un] ++ ce)) (mkConst ``Kt)
    let hd := #[mkConst (nmS s "WL"), mkRawNatLit D.K, mkRawNatLit D.μ, T.getNat |> mkRawNatLit]
    let ty := mkAppN (mkConst ``KtOk) #[mkApp (mkConst ``wt) tbE, mkRawNatLit T.getNat, mkConst (k.name s), mkApp2 (mkConst ``Option.some [0]) (mkConst ``Ky) (kyE k)]
    thmN (k.name s ++ `ok) ty (mkAppN (mkConst ``node_ok) (hd ++ #[mkConst un] ++ ce ++ #[mkConst TZ, kyE k, mkConst (TZ ++ `ok), rflT, rflT] ++ cp))

end Chess.R5.T.Ex
