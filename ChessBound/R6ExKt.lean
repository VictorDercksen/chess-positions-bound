import ChessBound.R6ExCmp
import ChessBound.R6ExBv
/-!
# Exact constants: the nodes of the table

`node_ok`: a node is correct if its number is, and its five neighbours for one more man of `D` are correct (or missing because there are too many men).
`mkT s t` writes all nodes for `t` officers of the set `s` with their proofs.
-/

namespace Chess.R5.T.Ex
open Count
set_option linter.constructorNameAsVariable false
set_option exponentiation.threshold 1000000
set_option maxRecDepth 100000

/-! ## Entries without classes at `M`'s king -/

/-- The packed letters `PL` are those of the table. -/
def PLok (tb : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat) (PL : List (List (List (List (List Nat))))) : Prop :=
  ∀ u < 17, ∀ b0 < 9, ∀ b1 < 13, ∀ x0 x1 E, E < 9 → pwl2 PL u b0 b1 x0 x1 E = PW tb (Iu u) b0 b1 x0 x1 E

noncomputable def chkZ (PL : List (List (List (List (List Nat))))) (t d0 d1 E z : Nat) : Bool :=
  and (Nat.ble t 26) (and (Nat.ble E 8) (Nat.beq (T0v (pwl2 PL) t d0 d1 E) z))

theorem z_ok {tb : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat} {PL : List (List (List (List (List Nat))))} (hP : PLok tb PL) {t d0 d1 E z : Nat}
    (h : chkZ PL t d0 d1 E z = true) : z = Vs (vT tb t d0 d1 E) := by
  have h : (Nat.ble t 26 && (Nat.ble E 8 && Nat.beq (T0v (pwl2 PL) t d0 d1 E) z)) = true := h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  have hE := Nat.le_of_ble_eq_true h.2.1
  rw [← (beq_iff _ _).1 h.2.2]
  exact T0v_ok tb okIs_ok (Nat.le_of_ble_eq_true h.1) d0 d1 E fun u hu b0 h0 b1 h1 x0 x1 => hP u hu b0 h0 b1 h1 x0 x1 E (by omega)

def A1 (P : Nat → Nat → Prop) : Nat → List (Option Nat) → Prop
  | _, [] => True
  | k, o :: l => (match o with | none => True | some v => P k v) ∧ A1 P (k + 1) l

def A2 (P : Nat → Nat → Nat → Prop) : Nat → List (List (Option Nat)) → Prop
  | _, [] => True
  | k, o :: l => A1 (P k) 0 o ∧ A2 P (k + 1) l

def A3 (P : Nat → Nat → Nat → Nat → Prop) : Nat → List (List (List (Option Nat))) → Prop
  | _, [] => True
  | k, o :: l => A2 (P k) 0 o ∧ A3 P (k + 1) l

theorem A1_ok {P : Nat → Nat → Prop} (l : List (Option Nat)) : ∀ k, A1 P k l → ∀ i v, nth l none i = some v → P (k + i) v := by
  induction l with
  | nil => intro k _ i v h; cases h
  | cons o l ih =>
    intro k h i v hv
    cases i with
    | zero => rw [nth_zero] at hv; subst hv; exact h.1
    | succ i => rw [nth_succ] at hv; have := ih (k + 1) h.2 i v hv; rwa [show k + 1 + i = k + (i + 1) by omega] at this

theorem A2_ok {P : Nat → Nat → Nat → Prop} (l : List (List (Option Nat))) : ∀ k, A2 P k l → ∀ i j v, nth (nth l [] i) none j = some v → P (k + i) j v := by
  induction l with
  | nil => intro k _ i j v h; cases h
  | cons o l ih =>
    intro k h i j v hv
    cases i with
    | zero => rw [nth_zero] at hv; have := A1_ok o 0 h.1 j v hv; rwa [Nat.zero_add] at this
    | succ i => rw [nth_succ] at hv; have := ih (k + 1) h.2 i j v hv; rwa [show k + 1 + i = k + (i + 1) by omega] at this

theorem A3_ok {P : Nat → Nat → Nat → Nat → Prop} (l : List (List (List (Option Nat)))) : ∀ k, A3 P k l → ∀ i j m v,
    nth (nth (nth l [] i) [] j) none m = some v → P (k + i) j m v := by
  induction l with
  | nil => intro k _ i j m v h; cases h
  | cons o l ih =>
    intro k h i j m v hv
    cases i with
    | zero => rw [nth_zero] at hv; have := A2_ok o 0 h.1 j m v hv; rwa [Nat.zero_add] at this
    | succ i => rw [nth_succ] at hv; have := ih (k + 1) h.2 i j m v hv; rwa [show k + 1 + i = k + (i + 1) by omega] at this

/-- What a list `TZ` has to satisfy. -/
def ZP (tb : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat) (t d0 d1 E v : Nat) : Prop := v = Vs (vT tb t d0 d1 E)

theorem TZ_of {tb : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat} {t : Nat} {TZ : List (List (List (Option Nat)))} (h : A3 (ZP tb t) 0 TZ) : TZok tb t TZ := by
  intro d0 d1 E v hv
  have := A3_ok TZ 0 h d0 d1 E v hv
  rwa [Nat.zero_add] at this

/-! ## Nodes -/

/-- A neighbour is correct or missing. -/
def Kid (w : Nat → List Cc → Nat) (T μ : Nat) (k : Kt) (o : Option Ky) : Prop :=
  match nrmO μ o with | none => k = .dead | some κ' => KtOk w T k (some κ')

noncomputable def okK (κ : Ky) (T : Nat) : Bool := and (okb κ) (Nat.ble κ.t T)

theorem node_ok {WL : L4} {K μ T u : Nat} {r q n b0 b1 : Kt} {TZ : List (List (List (Option Nat)))} (κ : Ky)
    (hT : TZok (tbW WL K μ) κ.t TZ) (hκ : okK κ T = true) (h : okU BV TZ κ u = true)
    (h1 : Kid (wt (tbW WL K μ)) T μ r (κ.add .rook true)) (h2 : Kid (wt (tbW WL K μ)) T μ q (κ.add .queen true))
    (h3 : Kid (wt (tbW WL K μ)) T μ n (κ.add .knight true)) (h4 : Kid (wt (tbW WL K μ)) T μ b0 (κ.add .bishop true))
    (h5 : Kid (wt (tbW WL K μ)) T μ b1 (κ.add .bishop false)) : KtOk (wt (tbW WL K μ)) T (.node u r q n b0 b1) (some κ) := by
  have hκ : (okb κ && Nat.ble κ.t T) = true := hκ
  rw [Bool.and_eq_true] at hκ
  have hb := hκ.1
  unfold okb at hb
  simp only [Bool.and_eq_true] at hb
  obtain ⟨a1, a2, a3, a4, a5, _, a7⟩ := hb
  have ok : κ.ok := ⟨Nat.le_of_ble_eq_true a1, Nat.le_of_ble_eq_true a2, Nat.le_of_ble_eq_true a3, Nat.le_of_ble_eq_true a4, Nat.le_of_ble_eq_true a5⟩
  have hM := Nat.le_of_ble_eq_true a7
  have hw : ∀ E X, E + 7 < X.length + μ → wt (tbW WL K μ) E X = 0 := wtW_zero
  exact KtOk.node κ (Uc_ok BV_ok hT hκ.1 h) ok (Nat.le_of_ble_eq_true hκ.2) (kid_ok hw ok hM h1) (kid_ok hw ok hM h2) (kid_ok hw ok hM h3)
    (kid_ok hw ok hM h4) (kid_ok hw ok hM h5)

/-! ## The generator -/

open Lean Elab Command

def onT : Expr := mkApp (mkConst ``Option [0]) natE
def noneE : Expr := mkApp (mkConst ``Option.none [0]) natE
def someE (e : Expr) : Expr := mkApp2 (mkConst ``Option.some [0]) natE e

def kyE (k : Key) : Expr :=
  match k.st with
  | [q, r, n, d, l] => mkAppN (mkConst ``Ky.mk) #[mkRawNatLit k.t, mkRawNatLit q, mkRawNatLit r, mkRawNatLit n, mkRawNatLit d, mkRawNatLit l, mkRawNatLit k.A, mkRawNatLit k.M, mkRawNatLit k.C]
  | _ => mkConst ``Ky.mk

/-- Proof of `P 0 l_0 ∧ P 1 l_1 ∧ ...`; `mk` gives proposition and proof of an entry. -/
def andE (l : List (Expr × Expr)) : Expr × Expr :=
  l.foldr (fun (p, h) (q, g) => (mkApp2 (mkConst ``And) p q, mkApp4 (mkConst ``And.intro) p q h g)) (mkConst ``True, mkConst ``True.intro)

/-- All nodes for `t` officers. -/
elab "mkT " s:str T:num t:num : command => do
  let s := s.getString; let t := t.getNat
  let D := setD s
  let keys := (allKeys D.μ)[t]!
  if keys.size = 0 then return
  let B := mkBV
  let P ← getPL s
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
      let pf := mkAppN (mkConst ``z_ok) (#[tbE, PLe, mkConst (nmS s "PL_ok")] ++ args ++ #[mkConst nm, rflT])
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
