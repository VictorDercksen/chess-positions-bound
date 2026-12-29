import ChessBound.R9Total
import ChessBound.R8Asm
/-!
# Assembly of stage C: main runs (`w1_*`), pawn runs (`p1_*`), two checkers with the own table (`s8_*`), castling, en passant (`esq_*`)

The structure `HyC` of the hypotheses is in `R9Hyp` (after the machines `E3`, `I3`).
-/

namespace Chess.R7.W
open Count R5 R6 DC

theorem PairW.mk {DK F R df dr c1 cl cr c2 c : Nat} (h1 : CardLE (PosA (AK F R df dr) DK F R df dr) c1)
    (hl : pwB F R df dr (df - 1) = false ∨ CardLE (PosA (AP (df - 1) (dr - 1)) DK F R df dr) cl)
    (hr : pwB F R df dr (df + 1) = false ∨ CardLE (PosA (AP (df + 1) (dr - 1)) DK F R df dr) cr)
    (h2 : CardLE (PosP DK F R df dr) c2) (hc : Nat.ble (c1 + (cl + cr) + c2) c = true) : PairW DK F R df dr c :=
  PairW.of h1 (fun q hq h => by
    subst hq
    rcases hl with hl | hl
    · rw [show q + 1 - 1 = q by omega, h] at hl; cases hl
    · exact hl) (fun h => hr.resolve_left fun h1 => by rw [h] at h1; cases h1) h2 hc

/-- The final count from tables of values, with the distance 4. -/
theorem finalW {L C Le : List (List Nat)} {N : Nat} (h : ∀ i < 64, SqW 4 (i / 8) (i % 8) (L.getD i [])) (hc : CasOK (cvL C))
    (he : ∀ i < 64, Ep.SqE (i / 8) (i % 8) (Le.getD i [])) (hN : Nat.ble (4 * total7 (fun F R => L.getD (8 * F + R) []) + Ep.NsE C Le) N = true) :
    ∃ f : {p : Position // Reachable p} → Fin N, Function.Injective f :=
  reachable_cardW (sqW_all h) hc (Ep.sqE_all he) (Nat.le_of_ble_eq_true hN)

end Chess.R7.W

namespace Chess.R7.W.Gen
open Lean Elab Command Meta Chess Chess.Count Chess.R5 Chess.R6 Chess.R7 Chess.R5.Gen Chess.R6.Gen Chess.R7.Gen Chess.R7.Ep.Gen

/-- Field of type `ty` of the structure `S`, from `h : S`. -/
def fieldOf (S : Name) (h ty : Expr) : CommandElabM (Option Expr) := do
  let some ci := (← getEnv).find? (S ++ `mk) | throwError "no {S}"
  let mut u := ci.type; let mut i := 0
  while u.isForall do
    if rawN u.bindingDomain! == ty then return some (.proj S i h)
    u := u.bindingBody!; i := i + 1
  return none

/-- Applies the generated theorem `n` to `h : HyC`; its hypotheses are chosen by their types. -/
def useHyC (h : Expr) (n : Name) : CommandElabM Expr := do
  let some ci := (← getEnv).find? n | throwError "no {n}"
  let mut t := ci.type; let mut e := c0 n
  let h8 := Expr.proj `Chess.R7.W.HyC 0 h
  while t.isForall do
    let ty := t.bindingDomain!
    let a ← match ← fieldOf `Chess.R7.W.HyC h ty with
      | some a => pure a
      | none => match ← fieldOf ``Chess.R7.V.Hy8 h8 ty with
        | some a => pure a
        | none => hyE (.proj ``Chess.R7.V.Hy8 0 h8) ty
    e := .app e a
    t := t.bindingBody!
  return e

/-- `sqC_F R : HyC → SqW 4 F R [...]`. -/
def addSqC (F R : Nat) : CommandElabM Unit := do
  let h := Expr.bvar 0
  let mut cs : List Nat := []
  let mut ps : List Expr := []
  let mut tot : Nat × Nat × Nat := (0, 0, 0)
  for i in List.range 32 do
    let df := i / 8; let dr := i % 8
    if adjK F R df dr then
      cs := cs ++ [0]; ps := ps ++ [rflB]
    else
      let sq := s!"{F}{R}_{df}{dr}"
      let v1 ← valOf (c7 s!"w1_{sq}"); let v2 ← valOf (c7 s!"s8_{sq}")
      let pw := fun (q : Nat) => do
        let A := eqE (c0 ``Bool) (mkAppN (c0 ``pwB) #[lit F, lit R, lit df, lit dr, lit q]) (c0 ``Bool.false)
        let v ← if pwB F R df dr q then valOf (c7 s!"p1_{sq}_{q}") else pure 0
        let B := mkApp3 (mkConst ``Chess.Count.CardLE [0]) (c0 ``Board) (mkAppN (c0 ``PosA) #[mkApp2 (c0 ``AP) (lit q) (lit (dr - 1)), lit 4, lit F, lit R, lit df, lit dr]) (lit v)
        let e ← if pwB F R df dr q then pure (mkApp3 (c0 ``Or.inr) A B (← useHyC h (c7 s!"p1_{sq}_{q}")))
          else pure (mkApp3 (c0 ``Or.inl) A B (rfE (c0 ``Bool) (c0 ``Bool.false)))
        return (v, e)
      let (vl, el) ← pw (df - 1); let (vr, er) ← pw (df + 1)
      let c := v1 + (vl + vr) + v2
      cs := cs ++ [c]
      tot := (tot.1 + v1, tot.2.1 + vl + vr, tot.2.2 + v2)
      ps := ps ++ [← apN ``PairW.mk [(`DK, lit 4), (`F, lit F), (`R, lit R), (`df, lit df), (`dr, lit dr), (`c1, lit v1), (`cl, lit vl), (`cr, lit vr), (`c2, lit v2), (`c, lit c)]
        [← useHyC h (c7 s!"w1_{sq}"), el, er, ← useHyC h (c7 s!"s8_{sq}"), rflB]]
  let csE := lnE cs
  let P := mkApp4 (c0 ``Paw) (lit 4) (lit F) (lit R) csE
  let mut pf := mkApp (c0 ``lt_zero) P
  for (p, i) in ps.zipIdx do
    let df := lit (i / 8); let dr := lit (i % 8)
    let A := isTrue (mkApp4 (c0 ``adjK) (lit F) (lit R) df dr)
    let B := mkApp6 (c0 ``PairW) (lit 4) (lit F) (lit R) df dr (lit cs[i]!)
    pf := mkApp4 (c0 ``lt_snoc) P (lit i) pf (if adjK F R (i / 8) (i % 8) then mkApp3 (c0 ``Or.inl) A B p else mkApp3 (c0 ``Or.inr) A B p)
  let Hy := c0 `Chess.R7.W.HyC
  addT (c7 s!"sqC_{F}{R}") (.forallE `h Hy (mkApp4 (c0 ``SqW) (lit 4) (lit F) (lit R) csE) .default)
    (.lam `h Hy (← apN ``SqW.of [(`DK, lit 4), (`F, lit F), (`R, lit R), (`cs, csE)] [pf]) .default)
  logT s!"sqC_{F}{R} {cs.foldl (· + ·) 0}: main {tot.1}, pawn {tot.2.1}, two checkers {tot.2.2}" 0

/-- `sqC : HyC → ∀ i < 64, SqW 4 (i / 8) (i % 8) (sqCL.getD i [])`. -/
def addAllC : CommandElabM Unit := do
  let mut L : List (List Nat) := []
  for i in List.range 64 do L := L ++ [← listOf (c7 s!"sqC_{i / 8}{i % 8}")]
  addE (c7 "sqCL") (lT (lT natT)) (llE L)
  let P := natLam `i (mkApp4 (c0 ``SqW) (lit 4) (mkApp2 (c0 ``Nat.div) (.bvar 0) (lit 8)) (mkApp2 (c0 ``Nat.mod) (.bvar 0) (lit 8))
    (mkApp4 (mkConst ``List.getD [0]) (lT natT) (e7 "sqCL") (.bvar 0) (listE natT [])))
  let mut pf := mkApp (c0 ``lt_zero) P
  for i in List.range 64 do
    pf := mkApp4 (c0 ``lt_snoc) P (lit i) pf (.app (e7 s!"sqC_{i / 8}{i % 8}") (.bvar 0))
  let ty := Expr.forallE `i natT (.forallE `h (mkApp4 (mkConst ``LT.lt [0]) natT (c0 ``instLTNat) (.bvar 0) (lit 64)) ((mkApp P (.bvar 1)).headBeta) .default) .default
  addT (c7 "sqC") (.forallE `h (c0 `Chess.R7.W.HyC) ty .default) (.lam `h (c0 `Chess.R7.W.HyC) pf .default)
  logInfo m!"pairs {4 * (L.map List.sum).sum}"

/-- `countC : HyC → HyE → ∃ f : reachable positions → Fin N, injective`. -/
def addCountC : CommandElabM Unit := do
  let mut L : List (List Nat) := []
  for i in List.range 64 do L := L ++ [← listOf (c7 s!"sqC_{i / 8}{i % 8}")]
  let mut Le : List (List Nat) := []
  for i in List.range 64 do Le := Le ++ [← listOf (c7 s!"esq_{i / 8}{i % 8}")]
  let C ← casTab
  let N := 4 * (L.map List.sum).sum + Chess.R7.Ep.NsE C Le
  let e ← apN ``finalW [(`L, e7 "sqCL"), (`C, e7 "casL"), (`Le, e7 "esqL"), (`N, lit N)]
    [.app (e7 "sqC") (.bvar 1), .app (e7 "cas") (.proj ``Chess.R7.V.Hy8 0 (.proj `Chess.R7.W.HyC 0 (.bvar 1))), .app (e7 "esq") (.bvar 0), rflB]
  addI (c7 "countC") (.lam `h (c0 `Chess.R7.W.HyC) (.lam `he (c0 ``Chess.R7.Ep.HyE) e .default) .default)
  logInfo m!"total {N}: pairs {4 * (L.map List.sum).sum}, castling {2 * castN (cvL C)}, en passant {Chess.R7.Ep.epR + 4 * (Le.map List.sum).sum}"

elab "r9_sq " f:num r:num : command => addSqC f.getNat r.getNat
elab "r9_all" : command => addAllC
elab "r9_count" : command => addCountC

end Chess.R7.W.Gen
