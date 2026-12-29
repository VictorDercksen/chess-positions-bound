import ChessBound.R8Rg
import ChessBound.R8ZGen
import ChessBound.R8ZIface
/-! # Set `Z`: rows for the exact constants, generator (as `R8Rg`) -/

namespace Chess.R5.T.Ex
open Count Lean Elab Command
set_option linter.constructorNameAsVariable false
set_option exponentiation.threshold 1000000
set_option maxRecDepth 100000

def prZ : Pr := ⟨R8.hX, 0, 1, 1⟩

/-- All rows for the tuples `lo ≤ i < hi` of `TU n`. -/
elab "mkRz " s:str T:num n:num lo:num hi:num : command => do
  let s := s.getString; let n := n.getNat; let D := setZ; let T := T.getNat
  let LL := mkConst (if s = "S" then ``LS else ``L2)
  let P := mkConst (``prZ)
  let w := mkApp (mkConst ``wt) (mkConst (nmS s "tb"))
  let t := mkRawNatLit (n - D.μ)
  let l := (tups n).toArray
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

/-- All tuples of `TU n` together. -/
elab "mkRaz " s:str T:num n:num : command => do
  let s := s.getString; let n := n.getNat; let D := setZ
  let LL := mkConst (if s = "S" then ``LS else ``L2)
  let P := mkConst (``prZ)
  let pr := mkAppN (mkConst ``TPL) #[mkApp (mkConst ``wt) (mkConst (nmS s "tb")), mkRawNatLit T.getNat, mkRawNatLit D.μ, LL, P, mkRawNatLit n]
  let l := (tups n).toArray
  let pf := (andE ((List.range l.size).map fun i => (mkApp pr (tuE l[i]!), mkConst (nmS s s!"Q{n}_{i}")))).2
  thmN (nmS s s!"Qa{n}") (mkApp3 (mkConst ``AllP) tuT pr (mkConst (tuN n))) pf

end Chess.R5.T.Ex
