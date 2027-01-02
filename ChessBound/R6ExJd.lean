import ChessBound.R6ExRow
/-!
# Exact constants: lists, masks and limits for the rows (data with checks)
-/

namespace Chess.R5.T.Ex
open Count
set_option linter.constructorNameAsVariable false
set_option exponentiation.threshold 1000000
set_option maxRecDepth 100000

/-! ## Masks -/

noncomputable def mkc (r : Nat) : Nat :=
  Sr (List.range 27) fun F0 => cnn (Nat.ble F0 r) (Nat.shiftLeft (dsum fun i => cnn (Nat.ble i.s (Nat.sub r F0)) 1208925819614629174706175) (Nat.mul sh F0))

theorem mkc_eq (r : Nat) : mkc r = Vs fun p => if Nat.ble ((iv (p % 675)).s + p / 675) r = true then Bx - 1 else 0 := by
  unfold mkc Vs
  rw [Sr_eq, show PP = 27 * 675 from rfl, S_range_mul]
  apply S_congr; intro F0 _
  rw [cnn_eq (p := F0 ≤ r) (by rw [Nat.ble_eq])]
  by_cases h : F0 ≤ r
  · rw [ite_eq_left h, sl_eq, dsum_eq, ← S_mul_right]
    apply S_congr; intro k hk
    rw [List.mem_range] at hk
    show _ = (if Nat.ble ((iv ((675 * F0 + k) % 675)).s + (675 * F0 + k) / 675) r = true then Bx - 1 else 0) * _
    rw [show (675 * F0 + k) % 675 = k by omega, show (675 * F0 + k) / 675 = F0 by omega, Nat.mul_assoc, e80]
    congr 1
    rw [cnn_eq (p := (iv k).s ≤ r - F0) (by rw [Nat.ble_eq]; rfl)]
    by_cases h1 : (iv k).s ≤ r - F0
    · rw [ite_eq_left h1, ite_eq_left (Nat.ble_eq_true_of_le (by omega))]; rfl
    · rw [ite_eq_right h1, ite_eq_right]; intro h2; have := Nat.le_of_ble_eq_true h2; omega
  · rw [ite_eq_right h]
    symm; apply S_eq_zero; intro k hk
    rw [List.mem_range] at hk
    show (if Nat.ble ((iv ((675 * F0 + k) % 675)).s + (675 * F0 + k) / 675) r = true then Bx - 1 else 0) * _ = 0
    rw [show (675 * F0 + k) / 675 = F0 by omega, ite_eq_right, Nat.zero_mul]
    intro h2; have := Nat.le_of_ble_eq_true h2; omega

theorem mc_ok {x r : Nat} {nx : Mc} (h : Nat.beq (mkc r) x = true) (hn : McOk nx (r + 1)) : McOk (.cons x nx) r :=
  .cons r (by rw [← mkc_eq]; exact ((beq_iff _ _).1 h).symm) hn

theorem lm_ok {V Sb Tp td : Nat} {q : Nat × Nat × Nat} (h : and (Nat.beq (repl (dsum (Vd q td))) V) (and (Nat.beq (repl (dsum (Sb1 td))) Sb) (Nat.beq (repl (dsum (Tp1 td))) Tp)) = true)
    (hq : q.1 ≤ q.2.2 ∧ q.2.1 ≤ q.2.2 ∧ 0 < q.2.2) : V = repl (dsum (Vd q td)) ∧ Sb = repl (dsum (Sb1 td)) ∧ Tp = repl (dsum (Tp1 td)) ∧ (q.1 ≤ q.2.2 ∧ q.2.1 ≤ q.2.2 ∧ 0 < q.2.2) := by
  have h : (Nat.beq _ _ && (Nat.beq _ _ && Nat.beq _ _)) = true := h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  exact ⟨((beq_iff _ _).1 h.1).symm, ((beq_iff _ _).1 h.2.1).symm, ((beq_iff _ _).1 h.2.2).symm, hq⟩

/-! ## Data -/

open Lean Elab Command

def flE : Fl → Expr | .o => mkConst ``Fl.o | .g => mkConst ``Fl.g | .h => mkConst ``Fl.h | .n => mkConst ``Fl.n
def bE (b : Bool) : Expr := mkConst (if b then ``true else ``false)
def ccT : Expr := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``Fl) (mkConst ``Bool)
def jN (c a b g h : Nat) : Name := .str `Chess.R5.T.Ex s!"J{c}{a}{b}{g}{h}"

elab "mkJ" : command => do
  let nil := mkApp (mkConst ``List.nil [0]) ccT
  let cons := fun (f : Fl) (c0 : Bool) (n : Name) =>
    mkApp3 (mkConst ``List.cons [0]) ccT (mkApp4 (mkConst ``Prod.mk [0, 0]) (mkConst ``Fl) (mkConst ``Bool) (flE f) (bE c0)) (mkConst n)
  let mut lc : List Expr := []
  for c in [0:2] do
    let mut la : List Expr := []
    for a in [0:5] do
      let mut lb : List Expr := []
      for b in [0:5-a] do
        let mut lg : List Expr := []
        for g in [0:5] do
          let mut lh : List Expr := []
          for h in [0:9] do
            let e := if h > 0 then cons .h (c == 1) (jN c a b g (h-1)) else if g > 0 then cons .g (c == 0) (jN c a b (g-1) 0)
              else if b > 0 then cons .o false (jN c a (b-1) 0 0) else if a > 0 then cons .o true (jN c (a-1) 0 0 0) else nil
            constN (jN c a b g h) e (lT ccT)
            lh := lh ++ [mkConst (jN c a b g h)]
          lg := lg ++ [lE (lT ccT) lh]
        lb := lb ++ [lE (lT (lT ccT)) lg]
      la := la ++ [lE (lT (lT (lT ccT))) lb]
    lc := lc ++ [lE (lT (lT (lT (lT ccT)))) la]
  constN `Chess.R5.T.Ex.JT (lE (lT (lT (lT (lT (lT ccT))))) lc) (lT (lT (lT (lT (lT (lT ccT))))))
mkJ

noncomputable def chkJ : Bool := (List.range 2).all fun c => (List.range 5).all fun a => (List.range (5 - a)).all fun b => (List.range 5).all fun g =>
  (List.range 9).all fun h => decide (jt JT c a b g h = jl (cb c) a b g h)

theorem chkJ_ok : chkJ = true := by decide +kernel

theorem JT_ok : JTok JT := by
  intro c hc a ha b hb hab g hg h hh
  have h1 := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 chkJ_ok c (List.mem_range.2 hc)) a
    (List.mem_range.2 ha)) b (List.mem_range.2 (by omega))) g (List.mem_range.2 hg)) h (List.mem_range.2 hh)
  exact of_decide_eq_true h1

/-- Digits by class vector, for all `F0`. -/
def packI (f : Iv → Nat → Nat) : Nat := joinB ((Array.range 27).map fun F0 => joinB (Isa.map fun i => f i F0) 80) 54000

elab "mkML" : command => do
  let nm := fun (r : Nat) => (.str `Chess.R5.T.Ex s!"mc{r}" : Name)
  for i in [0:27] do
    let r := 26 - i
    let x := packI fun i F0 => if i.s + F0 ≤ r then 2 ^ 80 - 1 else 0
    let nx := if r = 26 then mkConst ``Mc.nil else mkConst (nm (r + 1))
    constN (nm r) (mkApp2 (mkConst ``Mc.cons) (mkRawNatLit x) nx) (mkConst ``Mc)
    let pn := if r = 26 then mkApp2 (mkConst ``McOk.nil) (mkRawNatLit 27) (mkApp (mkConst ``Nat.le_refl) (mkRawNatLit 27)) else mkConst (nm (r + 1) ++ `ok)
    thmN (nm r ++ `ok) (mkApp2 (mkConst ``McOk) (mkConst (nm r)) (mkRawNatLit r)) (mkAppN (mkConst ``mc_ok) #[mkRawNatLit x, mkRawNatLit r, nx, rflT, pn])
  constN `Chess.R5.T.Ex.ML (lE (mkConst ``Mc) ((List.range 27).map fun r => mkConst (nm r))) (lT (mkConst ``Mc))
mkML

theorem ML_ok : MLok ML := by
  intro r hr
  match r, hr with
  | 0, _ => exact mc0.ok
  | 1, _ => exact mc1.ok
  | 2, _ => exact mc2.ok
  | 3, _ => exact mc3.ok
  | 4, _ => exact mc4.ok
  | 5, _ => exact mc5.ok
  | 6, _ => exact mc6.ok
  | 7, _ => exact mc7.ok
  | 8, _ => exact mc8.ok
  | 9, _ => exact mc9.ok
  | 10, _ => exact mc10.ok
  | 11, _ => exact mc11.ok
  | 12, _ => exact mc12.ok
  | 13, _ => exact mc13.ok
  | 14, _ => exact mc14.ok
  | 15, _ => exact mc15.ok
  | 16, _ => exact mc16.ok
  | 17, _ => exact mc17.ok
  | 18, _ => exact mc18.ok
  | 19, _ => exact mc19.ok
  | 20, _ => exact mc20.ok
  | 21, _ => exact mc21.ok
  | 22, _ => exact mc22.ok
  | 23, _ => exact mc23.ok
  | 24, _ => exact mc24.ok
  | 25, _ => exact mc25.ok
  | 26, _ => exact mc26.ok
  | n + 27, h => omega

/-- Weights at `D`'s king: line, knight, unit. -/
def qS (td : Nat) : Nat × Nat × Nat := ([915, 895, 880, 875, 860, 855].getD td 0, [952, 940, 935, 930, 923, 920].getD td 0, 1000)
def q2 (_td : Nat) : Nat × Nat × Nat := (49, 56, 64)

def alwM (td : Nat) (i : Iv) : Bool := i.o0 + i.o1 ≤ R6.lim6 td .o && i.g ≤ R6.lim6 td .g && i.h ≤ R6.lim6 td .h

elab "mkLm" : command => do
  let nm := fun (s : String) (td : Nat) => (.str `Chess.R5.T.Ex s!"{s}{td}" : Name)
  for td in [0:6] do
    constN (nm "lmS" td) (mkRawNatLit (packI fun i _ => if alwM td i then 2 ^ 79 - 1 else 0)) natE
    constN (nm "lmT" td) (mkRawNatLit (packI fun i _ => if alwM td i then 2 ^ 79 else 0)) natE
    for (s, q) in [("lmV", qS td), ("lmU", q2 td)] do
      constN (nm s td) (mkRawNatLit (packI fun i _ => if alwM td i then q.1 ^ (i.o0 + i.o1 + i.g) * q.2.1 ^ i.h * 2 ^ 26 / q.2.2 ^ i.s else 0)) natE
  for (l, s) in [("LS", "lmV"), ("L2", "lmU")] do
    constN (.str `Chess.R5.T.Ex l) (lE (mkConst ``Lm) ((List.range 6).map fun td =>
      mkApp3 (mkConst ``Lm.mk) (mkConst (nm s td)) (mkConst (nm "lmS" td)) (mkConst (nm "lmT" td)))) (lT (mkConst ``Lm))
mkLm

theorem LS_ok : LMok qS LS := by
  intro td hd
  match td, hd with
  | 0, _ => exact lm_ok (by decide +kernel) (by decide)
  | 1, _ => exact lm_ok (by decide +kernel) (by decide)
  | 2, _ => exact lm_ok (by decide +kernel) (by decide)
  | 3, _ => exact lm_ok (by decide +kernel) (by decide)
  | 4, _ => exact lm_ok (by decide +kernel) (by decide)
  | 5, _ => exact lm_ok (by decide +kernel) (by decide)
  | n + 6, h => omega

theorem L2_ok : LMok q2 L2 := by
  intro td hd
  match td, hd with
  | 0, _ => exact lm_ok (by decide +kernel) (by decide)
  | 1, _ => exact lm_ok (by decide +kernel) (by decide)
  | 2, _ => exact lm_ok (by decide +kernel) (by decide)
  | 3, _ => exact lm_ok (by decide +kernel) (by decide)
  | 4, _ => exact lm_ok (by decide +kernel) (by decide)
  | 5, _ => exact lm_ok (by decide +kernel) (by decide)
  | n + 6, h => omega


end Chess.R5.T.Ex
