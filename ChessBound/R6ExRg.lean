import ChessBound.R6ExJd
import ChessBound.R6ExFin
import ChessBound.R6CfTup
/-!
# Exact constants: the tuples with exact constants, generator for the rows

`TU n` lists `a, b, cap` and the two constants for `n` men. `TPL` is what is proved for a tuple; `mkR s n lo hi` proves it for a part of the list.
-/

namespace Chess.R5.T.Ex
open Count
set_option linter.constructorNameAsVariable false
set_option exponentiation.threshold 1000000
set_option maxRecDepth 100000

abbrev Tu := Nat × Nat × Nat × Nat × Nat

def TPL (w : Nat → List Cc → Nat) (T μ : Nat) (LL : List Lm) (P : Pr) (n : Nat) (x : Tu) : Prop :=
  ∃ k, Kid w T μ k (some ⟨n - μ, 0, 0, 0, 0, 0, 8 - x.1, min (8 - x.2.1) x.2.2.1, x.2.2.1⟩) ∧ Rws JT ML LL P k (n - μ) x.2.2.2.1 x.2.2.2.2

def AllP {α : Type} (P : α → Prop) : List α → Prop
  | [] => True
  | x :: l => P x ∧ AllP P l

theorem AllP_mem {α : Type} {P : α → Prop} {l : List α} (h : AllP P l) : ∀ x ∈ l, P x := by
  induction l with
  | nil => intro x hx; cases hx
  | cons y l ih =>
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h.1
    · exact ih h.2 x hx

/-- Rows for given `c`, `a`. -/
noncomputable def ckA (LL : List Lm) (P : Pr) (k : Kt) (t cE cI c a : Nat) : Bool := (List.range (Nat.sub 5 a)).all fun b => ckB JT ML LL P k t cE cI c a b

theorem rws_mk {LL : List Lm} {P : Pr} {k : Kt} {t cE cI : Nat} (h00 : ckA LL P k t cE cI 0 0 = true) (h01 : ckA LL P k t cE cI 0 1 = true)
    (h02 : ckA LL P k t cE cI 0 2 = true) (h03 : ckA LL P k t cE cI 0 3 = true) (h04 : ckA LL P k t cE cI 0 4 = true) (h10 : ckA LL P k t cE cI 1 0 = true)
    (h11 : ckA LL P k t cE cI 1 1 = true) (h12 : ckA LL P k t cE cI 1 2 = true) (h13 : ckA LL P k t cE cI 1 3 = true) (h14 : ckA LL P k t cE cI 1 4 = true) :
    Rws JT ML LL P k t cE cI := by
  intro c hc a ha b hb hab
  have key : ckA LL P k t cE cI c a = true → ckB JT ML LL P k t cE cI c a b = true := fun h =>
    List.all_eq_true.1 h b (List.mem_range.2 (by show b < 5 - a; omega))
  apply key
  match c, a, hc, ha with
  | 0, 0, _, _ => exact h00
  | 0, 1, _, _ => exact h01
  | 0, 2, _, _ => exact h02
  | 0, 3, _, _ => exact h03
  | 0, 4, _, _ => exact h04
  | 1, 0, _, _ => exact h10
  | 1, 1, _, _ => exact h11
  | 1, 2, _, _ => exact h12
  | 1, 3, _, _ => exact h13
  | 1, 4, _, _ => exact h14
  | c + 2, _, h, _ => omega
  | _, a + 5, _, h => omega

theorem nrmK_cap {μ t a b C : Nat} (ha : a ≤ 8) (hb : b ≤ 8) : nrmK μ ⟨t, 0, 0, 0, 0, 0, 8 - a, min (8 - b) C, C⟩ =
    nrmK μ ⟨t, 0, 0, 0, 0, 0, 8 - a, min (8 - b) (min C (16 - a - b)), min C (16 - a - b)⟩ := by
  unfold nrmK
  simp only
  have e1 : min C (8 - a + min (8 - b) C) = min (min C (16 - a - b)) (8 - a + min (8 - b) (min C (16 - a - b))) := by omega
  have e2 : min (8 - a) C = min (8 - a) (min C (16 - a - b)) := by omega
  have e3 : min (8 - b) C = min (8 - b) (min C (16 - a - b)) := by omega
  rw [← e1, ← e2, ← e3]; rfl

def prS : Pr := ⟨R6.fX, 0, 1, 1⟩
def prA : Pr := ⟨R6.mX, 2, 40, 1⟩
def prQ : Pr := ⟨R6.mX, 1, 74, 10⟩

/-! ## The generator -/

open Lean Elab Command

def tuT : Expr := let n := natE; let p := fun a b => mkApp2 (mkConst ``Prod [0, 0]) a b; p n (p n (p n (p n n)))
def tuE (x : Nat × Nat × Nat × Nat × Nat) : Expr :=
  let n := natE; let p := fun a b => mkApp2 (mkConst ``Prod [0, 0]) a b; let l := mkRawNatLit
  let m := fun (t : Expr) (a b : Expr) => mkApp4 (mkConst ``Prod.mk [0, 0]) n t a b
  m (p n (p n (p n n))) (l x.1) (m (p n (p n n)) (l x.2.1) (m (p n n) (l x.2.2.1) (m n (l x.2.2.2.1) (l x.2.2.2.2))))

def tuN (n : Nat) : Name := .str `Chess.R5.T.Ex s!"TU{n}"
elab "mkTU" : command => do for n in [19:27] do constN (tuN n) (lE tuT ((tups n).map tuE)) (lT tuT)
mkTU

/-- All rows for the tuples `lo ≤ i < hi` of `TU n`. -/
elab "mkR " s:str T:num n:num lo:num hi:num : command => do
  let s := s.getString; let n := n.getNat; let D := setD s; let T := T.getNat
  let LL := mkConst (if s = "S" then ``LS else ``L2)
  let P := mkConst (if s = "S" then ``prS else if s = "A" then ``prA else ``prQ)
  let w := mkApp (mkConst ``wt) (mkConst (nmS s "tb"))
  let t := mkRawNatLit (n - D.μ)
  let l := (tups n).toArray
  for i in [lo.getNat : min hi.getNat l.size] do
    let x := l[i]!
    let some k := rootK D.μ n x | throwError "root"
    let kE := mkConst (k.name s)
    let mut hs : Array Expr := #[]
    for c in [0:2] do for a in [0:5] do
      let nm := nmS s s!"r{n}_{i}_{c}{a}"
      thmN nm (eqT (mkAppN (mkConst ``ckA) #[LL, P, kE, t, mkRawNatLit x.2.2.2.1, mkRawNatLit x.2.2.2.2, mkRawNatLit c, mkRawNatLit a])) rflT
      hs := hs.push (mkConst nm)
    let rw := mkAppN (mkConst ``rws_mk) (#[LL, P, kE, t, mkRawNatLit x.2.2.2.1, mkRawNatLit x.2.2.2.2] ++ hs)
    let args := #[w, mkRawNatLit T, mkRawNatLit D.μ]
    let ky := mkAppN (mkConst ``Ky.mk) #[t, mkRawNatLit 0, mkRawNatLit 0, mkRawNatLit 0, mkRawNatLit 0, mkRawNatLit 0, mkRawNatLit (8 - x.1),
      mkRawNatLit (min (8 - x.2.1) x.2.2.1), mkRawNatLit x.2.2.1]
    let kid := mkAppN (mkConst ``Kid) (args ++ #[mkConst (k.name s), mkApp2 (mkConst ``Option.some [0]) (mkConst ``Ky) ky])
    let rows := fun (k : Expr) => mkAppN (mkConst ``Rws) #[mkConst `Chess.R5.T.Ex.JT, mkConst `Chess.R5.T.Ex.ML, LL, P, k, t, mkRawNatLit x.2.2.2.1, mkRawNatLit x.2.2.2.2]
    let kidB := mkAppN (mkConst ``Kid) (args ++ #[.bvar 0, mkApp2 (mkConst ``Option.some [0]) (mkConst ``Ky) ky])
    let pred := Expr.lam `k (mkConst ``Kt) (mkApp2 (mkConst ``And) kidB (rows (.bvar 0))) .default
    let pf := mkApp4 (mkConst ``Exists.intro [1]) (mkConst ``Kt) pred kE (mkApp4 (mkConst ``And.intro) kid (rows kE) (mkConst (k.name s ++ `ok)) rw)
    thmN (nmS s s!"R{n}_{i}") (mkAppN (mkConst ``TPL) (args ++ #[LL, P, mkRawNatLit n, tuE x])) pf

/-- All tuples of `TU n` together. -/
elab "mkRa " s:str T:num n:num : command => do
  let s := s.getString; let n := n.getNat; let D := setD s
  let LL := mkConst (if s = "S" then ``LS else ``L2)
  let P := mkConst (if s = "S" then ``prS else if s = "A" then ``prA else ``prQ)
  let pr := mkAppN (mkConst ``TPL) #[mkApp (mkConst ``wt) (mkConst (nmS s "tb")), mkRawNatLit T.getNat, mkRawNatLit D.μ, LL, P, mkRawNatLit n]
  let l := (tups n).toArray
  let pf := (andE ((List.range l.size).map fun i => (mkApp pr (tuE l[i]!), mkConst (nmS s s!"R{n}_{i}")))).2
  thmN (nmS s s!"Ra{n}") (mkApp3 (mkConst ``AllP) tuT pr (mkConst (tuN n))) pf

/-! ## Every condition with an exact constant is in the list -/

noncomputable def tuC (TU : List Tu) (n : Nat) : Bool :=
  (List.range 9).all fun a => (List.range 9).all fun b => (List.range (min a b + 1)).all fun f =>
    !(Nat.ble (n + a + b) 30 && (Nat.ble (2 * a + 2 * b + n) (38 + f) && (Nat.ble n (14 + (38 + f - (2 * a + 2 * b + n))) && Typ.Cf.exB n a b f))) ||
    TU.any fun x => Nat.beq x.1 a && (Nat.beq x.2.1 b && (Nat.beq x.2.2.1 (min (38 + f - (2 * a + 2 * b + n)) (16 - a - b)) &&
      (Nat.beq x.2.2.2.1 (Typ.Cf.cE n a b f) && Nat.beq x.2.2.2.2 (Typ.Cf.cI n a b f))))

theorem tuC_ok {TU : List Tu} {n a b f : Nat} (h : tuC TU n = true) (ha : a ≤ 8) (hb : b ≤ 8) (hfa : f ≤ a) (hfb : f ≤ b) (h1 : n + a + b ≤ 30)
    (h2 : 2 * a + 2 * b + n ≤ 38 + f) (h3 : n ≤ 14 + (38 + f - (2 * a + 2 * b + n))) (h4 : Typ.Cf.exB n a b f = true) :
    ((a, b, min (38 + f - (2 * a + 2 * b + n)) (16 - a - b), Typ.Cf.cE n a b f, Typ.Cf.cI n a b f) : Tu) ∈ TU := by
  have h := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 h a (List.mem_range.2 (by omega))) b
    (List.mem_range.2 (by omega))) f (List.mem_range.2 (by omega))
  rw [Nat.ble_eq_true_of_le h1, Nat.ble_eq_true_of_le h2, Nat.ble_eq_true_of_le h3, h4] at h
  simp only [Bool.and_self, Bool.not_true, Bool.false_or, List.any_eq_true, Bool.and_eq_true, beq_iff] at h
  obtain ⟨⟨x1, x2, x3, x4, x5⟩, hx, a1, a2, a3, a4, a5⟩ := h
  simp only at a1 a2 a3 a4 a5
  subst a1; subst a2; rw [← a3, ← a4, ← a5]; exact hx

set_option Elab.async false
theorem tu19 : tuC TU19 19 = true := by decide +kernel
theorem tu20 : tuC TU20 20 = true := by decide +kernel
theorem tu21 : tuC TU21 21 = true := by decide +kernel
theorem tu22 : tuC TU22 22 = true := by decide +kernel
theorem tu23 : tuC TU23 23 = true := by decide +kernel
theorem tu24 : tuC TU24 24 = true := by decide +kernel
theorem tu25 : tuC TU25 25 = true := by decide +kernel
theorem tu26 : tuC TU26 26 = true := by decide +kernel

end Chess.R5.T.Ex
