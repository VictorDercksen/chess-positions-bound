import ChessBound.R6ExKt
/-!
# Exact constants: a faster form of the entries without classes at `M`'s king

`PM` holds the numbers of `PL` in the order in which a sum needs them: by `x0`, `b0`, `b1`, `m + 1`, then the list for `v = 0 .. m` (`v` officers of `M` with a class,
`x1 = m - v` free ones of color 1).
-/

namespace Chess.R5.T.Ex
open Count
set_option linter.constructorNameAsVariable false
set_option exponentiation.threshold 1000000
set_option maxRecDepth 100000

abbrev PMt := List (List (List (List (List Nat))))

noncomputable def pmL (PM : PMt) (x0 b0 b1 m : Nat) : List Nat := nth (nth (nth (nth PM [] x0) [] b0) [] b1) [] m

/-- Starts of the blocks in one number. -/
noncomputable def psk (u : Nat) : Nat := Nat.mod (Nat.shiftRight 980143250393740390533965075540519391841213047899136 (Nat.mul 10 u)) 1024

theorem psk_ok : ∀ u < 17, psk u = nth psL 0 u := by decide +kernel

noncomputable def inn (E f1 : Nat) (L : List Nat) : Nat → Nat → Nat :=
  List.rec (fun _ _ => 0) (fun P _ ih x1 u => Nat.add (Nat.mul (chF (Nat.add x1 f1) f1) (pwr P (psk u) E)) (ih (Nat.pred x1) (Nat.succ u))) L

theorem inn_eq (E f1 : Nat) (L : List Nat) : ∀ x1 u, inn E f1 L x1 u = S (List.range L.length) fun v => chF (x1 - v + f1) f1 * pwr (nth L 0 v) (psk (u + v)) E := by
  induction L with
  | nil => intro x1 u; rfl
  | cons P L ih =>
    intro x1 u
    show chF (x1 + f1) f1 * pwr P (psk u) E + inn E f1 L (Nat.pred x1) (Nat.succ u) = _
    rw [ih, List.length_cons, S_range_succ']
    congr 1
    apply S_congr; intro v _
    rw [nth_succ, show Nat.pred x1 - v = x1 - (v + 1) by show x1 - 1 - v = _; omega, show Nat.succ u + v = u + (v + 1) by omega]

noncomputable def T0x (PM : PMt) (t d0 d1 E : Nat) : Nat :=
  rg 0 (Nat.succ t) fun F0 => Nat.shiftLeft (rg (Nat.sub d0 F0) (mn (Nat.succ d0) 9) fun b0 => Nat.mul (chF F0 (Nat.sub d0 b0))
    (Sr (List.range (mn (Nat.succ d1) 13)) fun b1 =>
      inn E (Nat.sub d1 b1) (pmL PM (Nat.sub F0 (Nat.sub d0 b0)) b0 b1 (Nat.sub (Nat.succ t) (Nat.add F0 (Nat.add d1 b0))))
        (Nat.sub t (Nat.add F0 (Nat.add d1 b0))) (Nat.add b0 b1))) (Nat.mul sh F0)

def PMok (PL : PMt) (PM : PMt) : Prop := PM.length ≤ 16 ∧ ∀ x0 < 16, ∀ b0 < 9, ∀ b1 < 13, pmL PM x0 b0 b1 0 = [] ∧ ∀ m, x0 + m < 16 →
  (pmL PM x0 b0 b1 (m + 1)).length = min (m + 1) (17 - (b0 + b1)) ∧
    ∀ v < min (m + 1) (17 - (b0 + b1)), nth (pmL PM x0 b0 b1 (m + 1)) 0 v = lk3 (nth (nth PL [] x0) [] (m - v)) (b0 + b1 + v) b0 b1

noncomputable def chkPM (PL PM : PMt) (x0 : Nat) : Bool :=
  (List.range 9).all fun b0 => (List.range 13).all fun b1 => and (Nat.beq (pmL PM x0 b0 b1 0).length 0) ((List.range (Nat.sub 16 x0)).all fun m =>
    and (Nat.beq (pmL PM x0 b0 b1 (Nat.succ m)).length (mn (Nat.succ m) (Nat.sub 17 (Nat.add b0 b1))))
      ((List.range (mn (Nat.succ m) (Nat.sub 17 (Nat.add b0 b1)))).all fun v =>
        Nat.beq (nth (pmL PM x0 b0 b1 (Nat.succ m)) 0 v) (lk3 (nth (nth PL [] x0) [] (Nat.sub m v)) (Nat.add (Nat.add b0 b1) v) b0 b1)))

theorem PM_of {PL PM : PMt} (hl : Nat.ble PM.length 16 = true) (h : ∀ x0 < 16, chkPM PL PM x0 = true)   : PMok PL PM := by
  refine ⟨Nat.le_of_ble_eq_true hl, ?_⟩
  intro x0 h0 b0 hb0 b1 hb1
  have h1 := List.all_eq_true.1 (List.all_eq_true.1 (h x0 h0) b0 (List.mem_range.2 hb0)) b1 (List.mem_range.2 hb1)
  have h1 : (Nat.beq _ _ && List.all _ _) = true := h1
  rw [Bool.and_eq_true, beq_iff] at h1
  refine ⟨List.eq_nil_of_length_eq_zero h1.1, fun m hm => ?_⟩
  have h2 := List.all_eq_true.1 h1.2 m (List.mem_range.2 (by show m < 16 - x0; omega))
  have h2 : (Nat.beq _ _ && List.all _ _) = true := h2
  rw [Bool.and_eq_true, beq_iff, mn_eq] at h2
  exact ⟨h2.1, fun v hv => (beq_iff _ _).1 (List.all_eq_true.1 h2.2 v (List.mem_range.2 hv))⟩

theorem T0x_eq {PL PM : PMt} (hP : PMok PL PM) {t d0 d1 : Nat} (h15 : t ≤ d0 + d1 + 15) (E : Nat) : T0x PM t d0 d1 E = T0w (pwl2 PL) t d0 d1 E := by
  unfold T0x T0w
  rw [rg_eq (Nat.le_refl _), rg_eq (Nat.le_refl _)]
  apply S_congr; intro F0 _
  split
  · congr 1
    rw [rg_eq (Nat.le_refl _), rg_eq (Nat.le_refl _)]
    apply S_congr; intro b0 hb0
    split
    · rename_i hc
      obtain ⟨c1, c2⟩ := hc
      have c1 : d0 - F0 ≤ b0 := c1
      rw [mn_eq] at c2
      have c2 : b0 < min (d0 + 1) 9 := c2
      rw [Sr_eq, Sr_eq, Nat.mul_eq, ← S_mul_left]
      apply S_congr; intro b1 hb1
      rw [mn_eq] at hb1
      have hb1 : b1 < min (d1 + 1) 13 := List.mem_range.1 hb1
      have eM : Nat.sub (Nat.succ t) (Nat.add F0 (Nat.add d1 b0)) = t + 1 - (F0 + (d1 + b0)) := rfl
      have eN : mn 17 (Nat.sub (Nat.succ t) (Nat.add F0 (Nat.sub d1 b1))) = min 17 (t + 1 - (F0 + (d1 - b1))) := mn_eq _ _
      have eX : Nat.sub F0 (Nat.sub d0 b0) = F0 - (d0 - b0) := rfl
      rw [eM, eN, eX]
      unfold rg
      rw [Sr_eq]
      by_cases hm : t + 1 ≤ F0 + (d1 + b0)
      · have e0 : pmL PM (F0 - (d0 - b0)) b0 b1 (t + 1 - (F0 + (d1 + b0))) = [] := by
          rw [show t + 1 - (F0 + (d1 + b0)) = 0 by omega]
          by_cases hx : F0 - (d0 - b0) < 16
          · exact (hP.2 _ hx b0 (by omega) b1 (by omega)).1
          · unfold pmL; rw [nth_len PM [] _ (by have := hP.1; omega)]; rfl
        rw [e0]
        show _ * 0 = _
        rw [show Nat.sub (min 17 (t + 1 - (F0 + (d1 - b1)))) (Nat.add b0 b1) = 0 by
          show min 17 (t + 1 - (F0 + (d1 - b1))) - (b0 + b1) = 0; omega]
        rfl
      · obtain ⟨m, hm'⟩ : ∃ m, t = F0 + (d1 + b0) + m := ⟨t - (F0 + (d1 + b0)), by omega⟩
        rw [show t + 1 - (F0 + (d1 + b0)) = m + 1 by omega]
        obtain ⟨_, z1⟩ := hP.2 (F0 - (d0 - b0)) (by omega) b0 (by omega) b1 (by omega)
        obtain ⟨z2, z3⟩ := z1 m (by omega)
        rw [inn_eq, z2, ← S_mul_left]
        rw [show Nat.sub (min 17 (t + 1 - (F0 + (d1 - b1)))) (Nat.add b0 b1) = min (m + 1) (17 - (b0 + b1)) by
          show min 17 (t + 1 - (F0 + (d1 - b1))) - (b0 + b1) = _; omega]
        apply S_congr; intro v hv
        rw [List.mem_range] at hv
        rw [z3 v hv, psk_ok _ (show Nat.add b0 b1 + v < 17 by show b0 + b1 + v < 17; omega)]
        have q1 : Nat.sub t (Nat.add F0 (Nat.add d1 b0)) - v + Nat.sub d1 b1 = Nat.sub (Nat.sub t (Nat.add (Nat.add b0 b1) v)) F0 := by
          show t - (F0 + (d1 + b0)) - v + (d1 - b1) = t - (b0 + b1 + v) - F0; omega
        have q2 : Nat.sub (Nat.sub (Nat.sub t (Nat.add (Nat.add b0 b1) v)) F0) (Nat.sub d1 b1) = m - v := by
          show t - (b0 + b1 + v) - F0 - (d1 - b1) = m - v; omega
        have q3 : pwl2 PL (Nat.add (Nat.add b0 b1) v) b0 b1 (F0 - (d0 - b0)) (m - v) E =
            pwr (lk3 (nth (nth PL [] (F0 - (d0 - b0))) [] (m - v)) (b0 + b1 + v) b0 b1) (nth psL 0 (b0 + b1 + v)) E := by
          unfold pwl2
          rw [show Nat.ble (Nat.add b0 b1) (Nat.add (Nat.add b0 b1) v) = true from Nat.ble_eq_true_of_le (show b0 + b1 ≤ b0 + b1 + v by omega)]; rfl
        show _ = Nat.mul (Nat.mul (chF F0 (Nat.sub d0 b0)) (chF (Nat.sub (Nat.sub t (Nat.add (Nat.add b0 b1) v)) F0) (Nat.sub d1 b1)))
          (pwl2 PL (Nat.add (Nat.add b0 b1) v) b0 b1 (F0 - (d0 - b0)) (Nat.sub (Nat.sub (Nat.sub t (Nat.add (Nat.add b0 b1) v)) F0) (Nat.sub d1 b1)) E)
        rw [q1, q2, q3]
        exact (Nat.mul_assoc _ _ _).symm
    · rfl
  · rfl

noncomputable def chkZx (PM : PMt) (t d0 d1 E z : Nat) : Bool :=
  and (Nat.ble t (Nat.add d0 (Nat.add d1 15))) (and (Nat.ble t 26) (and (Nat.ble E 8) (Nat.beq (T0x PM t d0 d1 E) z)))

theorem zx_ok {tb : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat} {PL PM : PMt} (hP : PLok tb PL) (hM : PMok PL PM) {t d0 d1 E z : Nat}
    (h : chkZx PM t d0 d1 E z = true) : z = Vs (vT tb t d0 d1 E) := by
  have h : (Nat.ble t (d0 + (d1 + 15)) && (Nat.ble t 26 && (Nat.ble E 8 && Nat.beq (T0x PM t d0 d1 E) z))) = true := h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  rw [T0x_eq hM (by have := Nat.le_of_ble_eq_true h.1; omega)] at h
  refine z_ok hP ?_
  show (Nat.ble t 26 && (Nat.ble E 8 && Nat.beq (T0w (pwl2 PL) t d0 d1 E) z)) = true
  rw [Bool.and_eq_true]; exact h.2

/-! ## The generator -/

open Lean Elab Command

/-- As `mkPs`, but every number is a constant of its own. -/
elab "mkPc " s:str r:num m:num : command => do
  let D := setD s.getString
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

/-- The entries of `PL` as expressions. -/
def getPLe (s : String) : CommandElabM (Array (Array (Array (Array (Array Expr))))) :=
  (Array.range 16).mapM fun x0 => (Array.range (16 - x0)).mapM fun x1 => do
    return (ents (← valOf (pN s x0 x1))).map fun a => (ents a).map fun b => ents b

def getPLc (s : String) : CommandElabM (Array (Array (Array (Array (Array Nat))))) := do
  (← getPLe s).mapM fun a => a.mapM fun b => b.mapM fun c => c.mapM fun d => d.mapM fun e => do
    match e with
    | .const n _ => return natOf' (← valOf n)
    | e => return natOf' e

/-- The numbers of `PL` in the order of `PM`, with the check. -/
elab "mkPM " s:str : command => do
  let s := s.getString
  let P ← getPLe s
  let mut l5 : List Expr := []
  for x0 in [0:16] do
    let mut l4 : List Expr := []
    for b0 in [0:9] do
      let mut l3 : List Expr := []
      for b1 in [0:13] do
        let mut l2 : List Expr := [lE natE []]
        for m in [0:16 - x0] do
          let l1 := (List.range (min (m + 1) (17 - (b0 + b1)))).map fun v =>
            (((P[x0]![m - v]!.getD (b0 + b1 + v) #[]).getD b0 #[]).getD b1 (mkRawNatLit 0))
          l2 := l2 ++ [lE natE l1]
        l3 := l3 ++ [lE (lT natE) l2]
      l4 := l4 ++ [lE (lT (lT natE)) l3]
    let nm := nmS s s!"PM{x0}"
    constN nm (lE (lT (lT (lT natE))) l4) (lT (lT (lT (lT natE))))
    l5 := l5 ++ [mkConst nm]
  constN (nmS s "PM") (lE (lT (lT (lT (lT natE)))) l5) (mkConst ``PMt)

/-- All nodes for `t` officers. -/
elab "mkTx " s:str T:num t:num : command => do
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

end Chess.R5.T.Ex
