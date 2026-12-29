import ChessBound.R7Hyp
import ChessBound.E7Asm
import ChessBound.R8TabC
import ChessBound.R8BtF2
import ChessBound.R8BtJ2
/-!
# Assembly of stage B: at most one checker as in `R7Count`, two checkers with the own table (`s8_*`), castling, en passant (`esq_*`)
-/

namespace Chess.R7.V
open Count R5 R6

/-- What the runs use: `Hy`, the own table for two checkers, the certificates of the two new machines. -/
structure Hy8 : Prop where
  hy : Hy
  t8E : Tab2 0 3 Chess.R8.gX Chess.R8.gXB Chess.R8.d2E
  t8I : Tab2 3 6 Chess.R8.gX Chess.R8.gXB Chess.R8.d2I
  mF2 : Chess.C7.F2.OK
  mJ2 : Chess.C7.J2.OK

theorem Hy8.of (h : Hy) (h1 : Chess.R8.TableS2M 0 3) (h2 : Chess.R8.TableS2M 3 6) (m1 : Chess.C7.F2.OK) (m2 : Chess.C7.J2.OK) : Hy8 :=
  ⟨h, Chess.R8.tab8E h1, Chess.R8.tab8I h2, m1, m2⟩

end Chess.R7.V

namespace Chess.R7.V.Gen
open Lean Elab Command Meta Chess Chess.Count Chess.R5 Chess.R6 Chess.R7 Chess.R5.Gen Chess.R6.Gen Chess.R7.Gen Chess.R7.Ep.Gen

/-- Applies the generated theorem `n` to `h : Hy8`; its hypotheses are chosen by their types. -/
def useHy8 (h : Expr) (n : Name) : CommandElabM Expr := do
  let some ci := (← getEnv).find? n | throwError "no {n}"
  let some c8 := (← getEnv).find? ``Hy8.mk | throwError "no Hy8"
  let mut t := ci.type; let mut e := c0 n
  while t.isForall do
    let ty := t.bindingDomain!
    let mut u := c8.type; let mut i := 0; let mut fnd : Option Expr := none
    while u.isForall do
      if rawN u.bindingDomain! == ty then fnd := some (.proj ``Hy8 i h)
      u := u.bindingBody!; i := i + 1
    e := .app e (← match fnd with | some a => pure a | none => hyE (.proj ``Hy8 0 h) ty)
    t := t.bindingBody!
  return e

/-- `sq8_F R : Hy8 → SqN 4 F R [...]`. -/
def addSq8A (F R : Nat) : CommandElabM Unit := do
  let h := Expr.bvar 0
  let mut cs : List Nat := []
  let mut ps : List (Expr ⊕ (Expr × Expr × Nat × Nat)) := []
  for i in List.range 32 do
    let df := i / 8; let dr := i % 8
    if adjK F R df dr then
      cs := cs ++ [0]; ps := ps ++ [.inl rflB]
    else
      let n1 := c7 s!"s1_{F}{R}_{df}{dr}"; let n2 := c7 s!"s8_{F}{R}_{df}{dr}"
      let v1 ← valOf n1; let v2 ← valOf n2
      cs := cs ++ [v1 + v2]; ps := ps ++ [.inr (← useHy8 h n1, ← useHy8 h n2, v1, v2)]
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
  let Hy := c0 ``Hy8
  addT (c7 s!"sq8_{F}{R}") (.forallE `h Hy (mkApp4 (c0 ``SqN) (lit 4) (lit F) (lit R) csE) .default)
    (.lam `h Hy (← apN ``SqN.of [(`DK, lit 4), (`F, lit F), (`R, lit R), (`cs, csE)] [pf]) .default)
  logT s!"sq8_{F}{R} {cs.foldl (· + ·) 0}" 0

/-- `sq8 : Hy8 → ∀ i < 64, SqN 4 (i / 8) (i % 8) (sq8L.getD i [])`. -/
def addAll8 : CommandElabM Unit := do
  let mut L : List (List Nat) := []
  for i in List.range 64 do L := L ++ [← listOf (c7 s!"sq8_{i / 8}{i % 8}")]
  addE (c7 "sq8L") (lT (lT natT)) (llE L)
  let P := natLam `i (mkApp4 (c0 ``SqN) (lit 4) (mkApp2 (c0 ``Nat.div) (.bvar 0) (lit 8)) (mkApp2 (c0 ``Nat.mod) (.bvar 0) (lit 8))
    (mkApp4 (mkConst ``List.getD [0]) (lT natT) (e7 "sq8L") (.bvar 0) (listE natT [])))
  let mut pf := mkApp (c0 ``lt_zero) P
  for i in List.range 64 do
    pf := mkApp4 (c0 ``lt_snoc) P (lit i) pf (.app (e7 s!"sq8_{i / 8}{i % 8}") (.bvar 0))
  let ty := Expr.forallE `i natT (.forallE `h (mkApp4 (mkConst ``LT.lt [0]) natT (c0 ``instLTNat) (.bvar 0) (lit 64)) ((mkApp P (.bvar 1)).headBeta) .default) .default
  addT (c7 "sq8") (.forallE `h (c0 ``Hy8) ty .default) (.lam `h (c0 ``Hy8) pf .default)
  logInfo m!"pairs {4 * (L.map List.sum).sum}"

/-- `count8 : Hy8 → HyE → ∃ f : reachable positions → Fin N, injective`. -/
def addCount8 : CommandElabM Unit := do
  let mut L : List (List Nat) := []
  for i in List.range 64 do L := L ++ [← listOf (c7 s!"sq8_{i / 8}{i % 8}")]
  let mut Le : List (List Nat) := []
  for i in List.range 64 do Le := Le ++ [← listOf (c7 s!"esq_{i / 8}{i % 8}")]
  let C ← casTab
  let N := 4 * (L.map List.sum).sum + Chess.R7.Ep.NsE C Le
  let e ← apN ``Chess.R7.Ep.final7E [(`L, e7 "sq8L"), (`C, e7 "casL"), (`Le, e7 "esqL"), (`N, lit N)]
    [.app (e7 "sq8") (.bvar 1), .app (e7 "cas") (.proj ``Hy8 0 (.bvar 1)), .app (e7 "esq") (.bvar 0), rflB]
  addI (c7 "count8") (.lam `h (c0 ``Hy8) (.lam `he (c0 ``Chess.R7.Ep.HyE) e .default) .default)
  logInfo m!"total {N}: pairs {4 * (L.map List.sum).sum}, castling {2 * castN (cvL C)}, en passant {Chess.R7.Ep.epR + 4 * (Le.map List.sum).sum}"

elab "r8_sq " f:num r:num : command => addSq8A f.getNat r.getNat
elab "r8_all" : command => addAll8
elab "r8_count" : command => addCount8

end Chess.R7.V.Gen
