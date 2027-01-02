import ChessBound.R6ExRg
import ChessBound.R8CfTup
/-!
# Own table for two checkers: rows for the exact constants, generator

As `R6ExRg` with the constants `d2N` and the factors `gX`. The nodes of the sets `A`, `Q` are those of `R6XAt*`, `R6XQt*`.
-/

namespace Chess.R5.T.Ex
open Count
set_option linter.constructorNameAsVariable false
set_option exponentiation.threshold 1000000
set_option maxRecDepth 100000

def prA2 : Pr := ⟨R8.gX, 2, 40, 1⟩
def prQ2 : Pr := ⟨R8.gX, 1, 74, 10⟩

/-! ## A row from its parts -/

theorem ckA0 (LL : List Lm) (P : Pr) (k : Kt) (t cE cI c : Nat) (h0 : ckB JT ML LL P k t cE cI c 0 0 = true) (h1 : ckB JT ML LL P k t cE cI c 0 1 = true) (h2 : ckB JT ML LL P k t cE cI c 0 2 = true) (h3 : ckB JT ML LL P k t cE cI c 0 3 = true) (h4 : ckB JT ML LL P k t cE cI c 0 4 = true) : ckA LL P k t cE cI c 0 = true := by
  show (List.range 5).all (fun b => ckB JT ML LL P k t cE cI c 0 b) = true
  rw [show List.range 5 = [0, 1, 2, 3, 4] by decide]
  simp only [List.all_cons, List.all_nil, h0, h1, h2, h3, h4, Bool.and_true]

theorem ckA1 (LL : List Lm) (P : Pr) (k : Kt) (t cE cI c : Nat) (h0 : ckB JT ML LL P k t cE cI c 1 0 = true) (h1 : ckB JT ML LL P k t cE cI c 1 1 = true) (h2 : ckB JT ML LL P k t cE cI c 1 2 = true) (h3 : ckB JT ML LL P k t cE cI c 1 3 = true) : ckA LL P k t cE cI c 1 = true := by
  show (List.range 4).all (fun b => ckB JT ML LL P k t cE cI c 1 b) = true
  rw [show List.range 4 = [0, 1, 2, 3] by decide]
  simp only [List.all_cons, List.all_nil, h0, h1, h2, h3, Bool.and_true]

theorem ckA2 (LL : List Lm) (P : Pr) (k : Kt) (t cE cI c : Nat) (h0 : ckB JT ML LL P k t cE cI c 2 0 = true) (h1 : ckB JT ML LL P k t cE cI c 2 1 = true) (h2 : ckB JT ML LL P k t cE cI c 2 2 = true) : ckA LL P k t cE cI c 2 = true := by
  show (List.range 3).all (fun b => ckB JT ML LL P k t cE cI c 2 b) = true
  rw [show List.range 3 = [0, 1, 2] by decide]
  simp only [List.all_cons, List.all_nil, h0, h1, h2, Bool.and_true]

theorem ckA3 (LL : List Lm) (P : Pr) (k : Kt) (t cE cI c : Nat) (h0 : ckB JT ML LL P k t cE cI c 3 0 = true) (h1 : ckB JT ML LL P k t cE cI c 3 1 = true) : ckA LL P k t cE cI c 3 = true := by
  show (List.range 2).all (fun b => ckB JT ML LL P k t cE cI c 3 b) = true
  rw [show List.range 2 = [0, 1] by decide]
  simp only [List.all_cons, List.all_nil, h0, h1, Bool.and_true]

theorem ckA4 (LL : List Lm) (P : Pr) (k : Kt) (t cE cI c : Nat) (h0 : ckB JT ML LL P k t cE cI c 4 0 = true) : ckA LL P k t cE cI c 4 = true := by
  show (List.range 1).all (fun b => ckB JT ML LL P k t cE cI c 4 b) = true
  rw [show List.range 1 = [0] by decide]
  simp only [List.all_cons, List.all_nil, h0, Bool.and_true]

/-! ## The generator -/

open Lean Elab Command

def tvN (n : Nat) : Name := .str `Chess.R5.T.Ex s!"TV{n}"
/-- As `tups`, constants of `R8Const`. -/
def tupt (n : Nat) : List (Nat × Nat × Nat × Nat × Nat) := Id.run do
  let mut r := []
  for a in [0:9] do for b in [0:9] do for f in [0:min a b + 1] do
    if n + a + b ≤ 30 && 2 * a + 2 * b + n ≤ 38 + f then
      let C := min (38 + f - 2 * a - 2 * b - n) (16 - a - b)
      if n ≤ 14 + C && C + 12 ≤ n then
        if !r.any (fun y => y.1 == a && y.2.1 == b && y.2.2.1 == C) then r := r ++ [(a, b, C, R8.d2N 0 n a b f, R8.d2N 3 n a b f)]
  return r

elab "mkTV" : command => do for n in [19:27] do constN (tvN n) (lE tuT ((tupt n).map tuE)) (lT tuT)
mkTV

/-- All rows for the tuples `lo ≤ i < hi` of `TV n`. -/
elab "mkR2 " s:str T:num n:num lo:num hi:num : command => do
  let s := s.getString; let n := n.getNat; let D := setD s; let T := T.getNat
  let LL := mkConst (if s = "S" then ``LS else ``L2)
  let P := mkConst (if s = "S" then ``prS else if s = "A" then ``prA2 else ``prQ2)
  let w := mkApp (mkConst ``wt) (mkConst (nmS s "tb"))
  let t := mkRawNatLit (n - D.μ)
  let l := (tupt n).toArray
  for i in [lo.getNat : min hi.getNat l.size] do
    let x := l[i]!
    let some k := rootK D.μ n x | throwError "root"
    let kE := mkConst (k.name s)
    let mut hs : Array Expr := #[]
    for c in [0:2] do for a in [0:5] do
      let nm := nmS s s!"q{n}_{i}_{c}{a}"
      let ar := #[LL, P, kE, t, mkRawNatLit x.2.2.2.1, mkRawNatLit x.2.2.2.2, mkRawNatLit c]
      let mut bs : Array Expr := #[]
      for b in [0:5 - a] do
        let nb := nmS s s!"q{n}_{i}_{c}{a}{b}"
        thmN nb (eqT (mkAppN (mkConst ``ckB) (#[mkConst `Chess.R5.T.Ex.JT, mkConst `Chess.R5.T.Ex.ML] ++ ar ++ #[mkRawNatLit a, mkRawNatLit b]))) rflT
        bs := bs.push (mkConst nb)
      thmN nm (eqT (mkAppN (mkConst ``ckA) (ar ++ #[mkRawNatLit a]))) (mkAppN (mkConst (.str `Chess.R5.T.Ex s!"ckA{a}")) (ar ++ bs))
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
    thmN (nmS s s!"Q{n}_{i}") (mkAppN (mkConst ``TPL) (args ++ #[LL, P, mkRawNatLit n, tuE x])) pf

/-- All tuples of `TV n` together. -/
elab "mkRa2 " s:str T:num n:num : command => do
  let s := s.getString; let n := n.getNat; let D := setD s
  let LL := mkConst (if s = "S" then ``LS else ``L2)
  let P := mkConst (if s = "S" then ``prS else if s = "A" then ``prA2 else ``prQ2)
  let pr := mkAppN (mkConst ``TPL) #[mkApp (mkConst ``wt) (mkConst (nmS s "tb")), mkRawNatLit T.getNat, mkRawNatLit D.μ, LL, P, mkRawNatLit n]
  let l := (tupt n).toArray
  let pf := (andE ((List.range l.size).map fun i => (mkApp pr (tuE l[i]!), mkConst (nmS s s!"Q{n}_{i}")))).2
  thmN (nmS s s!"Qa{n}") (mkApp3 (mkConst ``AllP) tuT pr (mkConst (tvN n))) pf

/-! ## Every condition with an exact constant is in the list -/

noncomputable def tvC (TU : List Tu) (n : Nat) : Bool :=
  (List.range 9).all fun a => (List.range 9).all fun b => (List.range (min a b + 1)).all fun f =>
    !(Nat.ble (n + a + b) 30 && (Nat.ble (2 * a + 2 * b + n) (38 + f) && (Nat.ble n (14 + (38 + f - (2 * a + 2 * b + n))) && Typ.Cf.exB n a b f))) ||
    TU.any fun x => Nat.beq x.1 a && (Nat.beq x.2.1 b && (Nat.beq x.2.2.1 (min (38 + f - (2 * a + 2 * b + n)) (16 - a - b)) &&
      (Nat.beq x.2.2.2.1 (Typ.Cg.cE n a b f) && Nat.beq x.2.2.2.2 (Typ.Cg.cI n a b f))))

theorem tvC_ok {TU : List Tu} {n a b f : Nat} (h : tvC TU n = true) (ha : a ≤ 8) (hb : b ≤ 8) (hfa : f ≤ a) (hfb : f ≤ b) (h1 : n + a + b ≤ 30)
    (h2 : 2 * a + 2 * b + n ≤ 38 + f) (h3 : n ≤ 14 + (38 + f - (2 * a + 2 * b + n))) (h4 : Typ.Cf.exB n a b f = true) :
    ((a, b, min (38 + f - (2 * a + 2 * b + n)) (16 - a - b), Typ.Cg.cE n a b f, Typ.Cg.cI n a b f) : Tu) ∈ TU := by
  have h := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 h a (List.mem_range.2 (by omega))) b
    (List.mem_range.2 (by omega))) f (List.mem_range.2 (by omega))
  rw [Nat.ble_eq_true_of_le h1, Nat.ble_eq_true_of_le h2, Nat.ble_eq_true_of_le h3, h4] at h
  simp only [Bool.and_self, Bool.not_true, Bool.false_or, List.any_eq_true, Bool.and_eq_true, beq_iff] at h
  obtain ⟨⟨x1, x2, x3, x4, x5⟩, hx, a1, a2, a3, a4, a5⟩ := h
  simp only at a1 a2 a3 a4 a5
  subst a1; subst a2; rw [← a3, ← a4, ← a5]; exact hx

set_option Elab.async false
theorem tv19 : tvC TV19 19 = true := by decide +kernel
theorem tv20 : tvC TV20 20 = true := by decide +kernel
theorem tv21 : tvC TV21 21 = true := by decide +kernel
theorem tv22 : tvC TV22 22 = true := by decide +kernel
theorem tv23 : tvC TV23 23 = true := by decide +kernel
theorem tv24 : tvC TV24 24 = true := by decide +kernel
theorem tv25 : tvC TV25 25 = true := by decide +kernel
theorem tv26 : tvC TV26 26 = true := by decide +kernel

end Chess.R5.T.Ex
