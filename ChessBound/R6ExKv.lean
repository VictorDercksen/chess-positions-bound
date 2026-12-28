import ChessBound.R6ExKu
/-! # Exact constants: generator of the nodes for more than 15 officers -/

namespace Chess.R5.T.Ex
open Count Lean Elab Command

/-- As `mkTx`; for `t > d0 + d1 + 15` (all entries are 0) with `z_ok`. -/
elab "mkTy " s:str T:num t:num : command => do
  let s := s.getString; let t := t.getNat
  let D := setD s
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
