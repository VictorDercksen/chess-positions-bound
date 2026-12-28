import ChessBound.E7Gen
import ChessBound.E7BtP
import ChessBound.E7BtPt
import ChessBound.R7Hyp
/-!
# Assembly of the runs for the positions with an en passant target
-/

namespace Chess.R7.Ep
open Count R5 R6 DC

/-- What the runs use: the table for at most one checker with the constants `c7I`, the certificates of the two machines. -/
structure HyE : Prop where
  t : Tab1 0 6 fE fEB c7I
  mP : Chess.C7.P.OK
  mPt : Chess.C7.Pt.OK

theorem HyE.of (h : Hy) (m1 : Chess.C7.P.OK) (m2 : Chess.C7.Pt.OK) : HyE := ⟨tabE h.t1E h.t1I, m1, m2⟩

theorem sqE_all {L : List (List Nat)} (h : ∀ i < 64, SqE (i / 8) (i % 8) (L.getD i [])) : ∀ F < 8, ∀ R < 8, SqE F R (L.getD (8 * F + R) []) :=
  fun F h1 R h2 => by
    have := h (8 * F + R) (by omega)
    rwa [show (8 * F + R) / 8 = F by omega, show (8 * F + R) % 8 = R by omega] at this

/-- Values of all pairs from a table: entry `8 F + R`, then `8 df + dr`. -/
def tE (L : List (List Nat)) (F R : Nat) : List Nat := L.getD (8 * F + R) []

/-- Bound for the positions with a castling right or an en passant target, `castN` from the table `C`. -/
def NsE (C L : List (List Nat)) : Nat := 2 * castN (cvL C) + (epR + 4 * totalE (tE L))

/-- The final count from tables of values, with the distance 4. -/
theorem final7E {L C Le : List (List Nat)} {N : Nat} (h : ∀ i < 64, SqN 4 (i / 8) (i % 8) (L.getD i [])) (hc : CasOK (cvL C))
    (he : ∀ i < 64, SqE (i / 8) (i % 8) (Le.getD i [])) (hN : Nat.ble (4 * total7 (fun F R => L.getD (8 * F + R) []) + NsE C Le) N = true) :
    ∃ f : {p : Position // Reachable p} → Fin N, Function.Injective f :=
  reachable_card7E (sq_all h) hc (sqE_all he) (Nat.le_of_ble_eq_true hN)

end Chess.R7.Ep

namespace Chess.R7.Ep.Gen
open Lean Elab Command Meta Chess Chess.Count Chess.R5 Chess.R6 Chess.R7 Chess.R7.Ep Chess.R5.Gen Chess.R6.Gen Chess.R7.Gen

/-- `esq_F R : HyE → SqE F R [...]`. -/
def addSqEA (F R : Nat) : CommandElabM Unit := do
  let h := Expr.bvar 0
  let hy := fun (i : Nat) => Expr.proj ``HyE i h
  let mut cs : List Nat := []
  for i in List.range 64 do
    cs := cs ++ [← if adjK F R (i / 8) (i % 8) then pure 0 else valOf (c7 s!"e1_{F}{R}_{i / 8}{i % 8}")]
  let csE := lnE cs
  let P := mkApp3 (c0 ``PaE) (lit F) (lit R) csE
  let mut pf := mkApp (c0 ``lt_zero) P
  for i in List.range 64 do
    let df := i / 8; let dr := i % 8
    let A := isTrue (mkApp4 (c0 ``adjK) (lit F) (lit R) (lit df) (lit dr))
    let B := mkApp3 (mkConst ``Chess.Count.CardLE [0]) (mkApp2 (mkConst ``Prod [0, 0]) natT (c0 ``Board)) (mkAppN (c0 ``PosE) #[lit F, lit R, lit df, lit dr]) (lit cs[i]!)
    let q := if adjK F R df dr then mkApp3 (c0 ``Or.inl) A B rflB else mkApp3 (c0 ``Or.inr) A B (mkApp3 (e7 s!"e1_{F}{R}_{df}{dr}") (hy 0) (hy 1) (hy 2))
    pf := mkApp4 (c0 ``lt_snoc) P (lit i) pf q
  let Hy := c0 ``HyE
  addT (c7 s!"esq_{F}{R}") (.forallE `h Hy (mkApp3 (c0 ``SqE) (lit F) (lit R) csE) .default)
    (.lam `h Hy (← apN ``SqE.of [(`F, lit F), (`R, lit R), (`cs, csE)] [pf]) .default)
  logT s!"esq_{F}{R} {cs.foldl (· + ·) 0}" 0

/-- The numbers of the type `... → Sq.. [...]` of a theorem. -/
def listOf (n : Name) : CommandElabM (List Nat) := do
  let some ci := (← getEnv).find? n | throwError "no {n}"
  let mut t := ci.type
  while t.isForall do t := t.bindingBody!
  let mut l := t.appArg!; let mut a : List Nat := []
  while l.isAppOf ``List.cons do
    let .lit (.natVal v) := l.getAppArgs[1]! | throwError "value"
    a := a ++ [v]; l := l.getAppArgs[2]!
  return a

/-- `esq : HyE → ∀ i < 64, SqE (i / 8) (i % 8) (esqL.getD i [])`. -/
def addFinalE : CommandElabM Unit := do
  let mut L : List (List Nat) := []
  for i in List.range 64 do L := L ++ [← listOf (c7 s!"esq_{i / 8}{i % 8}")]
  addE (c7 "esqL") (lT (lT natT)) (llE L)
  let P := natLam `i (mkApp3 (c0 ``SqE) (mkApp2 (c0 ``Nat.div) (.bvar 0) (lit 8)) (mkApp2 (c0 ``Nat.mod) (.bvar 0) (lit 8))
    (mkApp4 (mkConst ``List.getD [0]) (lT natT) (e7 "esqL") (.bvar 0) (listE natT [])))
  let mut pf := mkApp (c0 ``lt_zero) P
  for i in List.range 64 do
    pf := mkApp4 (c0 ``lt_snoc) P (lit i) pf (.app (e7 s!"esq_{i / 8}{i % 8}") (.bvar 0))
  let ty := Expr.forallE `i natT (.forallE `h (mkApp4 (mkConst ``LT.lt [0]) natT (c0 ``instLTNat) (.bvar 0) (lit 64)) ((mkApp P (.bvar 1)).headBeta) .default) .default
  addT (c7 "esq") (.forallE `h (c0 ``HyE) ty .default) (.lam `h (c0 ``HyE) pf .default)
  logInfo m!"en passant without rights {4 * (L.map List.sum).sum}, with rights {epR}"

/-- `count7E : Hy → HyE → ∃ f : reachable positions → Fin N, injective`, from the squares of `R7Count` and `esq`. -/
def addCount : CommandElabM Unit := do
  let mut L : List (List Nat) := []
  for i in List.range 64 do L := L ++ [← listOf (c7 s!"sq_{i / 8}{i % 8}")]
  let mut Le : List (List Nat) := []
  for i in List.range 64 do Le := Le ++ [← listOf (c7 s!"esq_{i / 8}{i % 8}")]
  let C ← casTab
  let N := 4 * (L.map List.sum).sum + NsE C Le
  let P := natLam `i (mkApp4 (c0 ``SqN) (lit 4) (mkApp2 (c0 ``Nat.div) (.bvar 0) (lit 8)) (mkApp2 (c0 ``Nat.mod) (.bvar 0) (lit 8))
    (mkApp4 (mkConst ``List.getD [0]) (lT natT) (e7 "sqL") (.bvar 0) (listE natT [])))
  let mut pf := mkApp (c0 ``lt_zero) P
  for i in List.range 64 do
    pf := mkApp4 (c0 ``lt_snoc) P (lit i) pf (.app (e7 s!"sq_{i / 8}{i % 8}") (.bvar 1))
  let e ← apN ``final7E [(`L, e7 "sqL"), (`C, e7 "casL"), (`Le, e7 "esqL"), (`N, lit N)] [pf, .app (e7 "cas") (.bvar 1), .app (e7 "esq") (.bvar 0), rflB]
  addI (c7 "count7E") (.lam `h (c0 `Chess.R7.Hy) (.lam `he (c0 ``HyE) e .default) .default)
  logInfo m!"total {N}: pairs {4 * (L.map List.sum).sum}, castling {2 * castN (cvL C)}, en passant {epR + 4 * (Le.map List.sum).sum}"

elab "e7_sq " f:num r:num : command => addSqEA f.getNat r.getNat
elab "e7_final" : command => addFinalE
elab "e7_count" : command => addCount

end Chess.R7.Ep.Gen
