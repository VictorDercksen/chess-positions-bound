import ChessBound.R9Run
import ChessBound.R9Main
import ChessBound.E7Pair
import ChessBound.R7Feq
/-!
# The marks for a pair of kings, and the statements used by the programs of stage C

`M`'s king on `F R`, `D`'s king on `df dr`. White pawns attack `D`'s king from `(df ± 1, dr - 1)`, black pawns `M`'s king from `(F ± 1, R + 1)`. A file has at
most one mark; that of `M`'s king goes first.
-/

namespace Chess.R7.W
open Count R5 R6

/-- Files whose mark belongs to `M`'s king. -/
def fM (F R d : Nat) : Bool := (Nat.beq (d + 1) F || Nat.beq d (F + 1)) && Nat.blt R 6
/-- Files whose mark belongs to `D`'s king. -/
def fD (F R df dr d : Nat) : Bool := (Nat.beq (d + 1) df || Nat.beq d (df + 1)) && Nat.ble 2 dr && !fM F R d
/-- The marked squares. -/
def mkK (F R df dr f r : Nat) : Bool := (fM F R f && Nat.beq r (R + 1)) || (fD F R df dr f && Nat.beq (r + 1) dr)

/-- The files of the main run. -/
def fileK (val : Of → Nat) (E : Nat → Nat → Nat) (K DK F R df dr : Nat) : Nat → Fr := fileW E (VG val E K) (mkK F R df dr) DK F R df dr

/-- The machine of a run. -/
def BK (B B' : Mch) (F R df dr : Nat) : Mch := BW (fD F R df dr) B B'

theorem HC7_congrB {B B1 : Mch} (top : Nat → Nat → Nat) (fl : Nat → Fr) (k : Nat) (h : ∀ j < k, B (7 - j) = B1 (7 - j)) :
    Ep.HC7 B top fl k = Ep.HC7 B1 top fl k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext t j i
    simp only [Ep.HC7]
    rw [ih fun j hj => h j (by omega), h k (by omega)]

/-- Same files and same tables. -/
def FEqB (k : Nat) (fl fl' : Nat → Fr) (B B' : Mch) : Prop := FEq k fl fl' ∧ ∀ j < k, B (7 - j) = B' (7 - j)
theorem FEqB.zero (fl fl' : Nat → Fr) (B B' : Mch) : FEqB 0 fl fl' B B' := ⟨FEq.zero _ _, fun _ h => absurd h (Nat.not_lt_zero _)⟩
theorem FEqB.succ {k : Nat} {fl fl' : Nat → Fr} {B B' : Mch} {f : Fr} (h : FEqB k fl fl' B B') (h1 : fl (7 - k) = f) (h2 : fl' (7 - k) = f)
    (h3 : B (7 - k) = B' (7 - k)) : FEqB (k + 1) fl fl' B B' := ⟨h.1.succ h1 h2, fun j hj => by
  rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h4 | rfl
  · exact h.2 j h4
  · exact h3⟩

theorem VecS.congrW {p m : Nat} {L : List Nat} {V : Nat → Nat → Nat} {B B' : Mch} {top : Nat → Nat → Nat} {fl fl' : Nat → Fr} {k e : Nat}
    (h : VecP p m L V (Ep.HC7 B top fl k) e) (hf : FEqB k fl fl' B B') : VecP p m L V (Ep.HC7 B' top fl' k) e := by
  rw [← HC7_congrB top fl' k hf.2, ← Ep.HC7_congr B top fl fl' k hf.1]
  exact h

/-- The statement of a main run. -/
def RunK (F R df dr DK : Nat) (val : Of → Nat) (E : Nat → Nat → Nat) (K : Nat) (H : PS → Nat → Nat) (X : Nat) : Prop :=
  S (List.range 8) (fun s => VFM (fD F R df dr) H (fileK val E K DK F R df dr) 8 ⟨0, 0, 0, 0⟩ 0 s) ≤ X

/-- Boards of the main run. -/
def AK (F R df dr : Nat) : (Nat → Nat → Sh) → Prop := AW (fD F R df dr) (mkK F R df dr)

theorem RunK.rba {F R df dr DK : Nat} {val : Of → Nat} {E : Nat → Nat → Nat} {K : Nat} {H : PS → Nat → Nat} {X : Nat} (h : RunK F R df dr DK val E K H X)
    (hv : ValOK val) (hs : (Nat.ble 1 K && Nat.blt df 8 && Nat.blt dr 8 && Nat.ble 1 DK) = true) :
    RBA (AK F R df dr) DK F R df dr val K (R5.PP (eK7 E F R df dr)) H X := RBA.mkW hv hs h

end Chess.R7.W
