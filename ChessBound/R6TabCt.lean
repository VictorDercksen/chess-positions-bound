import ChessBound.R6TabTup
import ChessBound.R6TabData
import ChessBound.R5TableC30
/-!
# Table for typed squares, part 9: the four certificates

`cS`: at most one checker; `cA`, `cB`: two marked men (all types but `bO`, type `bO`); `cQ`: one marked man and a pawn. The tables `XL0 .. XL30` for
the letters of `D` are those of `R5Table`.
-/

namespace Chess.R5.T.Typ
open Count
set_option maxRecDepth 100000

abbrev woS : List Nat := [920, 905, 890, 875, 860, 860]
abbrev whS : List Nat := [960, 945, 945, 930, 923, 930]
abbrev wo2 : List Nat := [49, 49, 49, 49, 49, 49]
abbrev wh2 : List Nat := [56, 56, 56, 56, 56, 56]

abbrev cS : Ct := ⟨cmS, 0, 1, 1, 1000, woS, whS, R6.fT6⟩
abbrev cA : Ct := ⟨cmA, 2, 40, 1, 64, wo2, wh2, R6.mT6⟩
abbrev cB : Ct := ⟨cmB, 2, 122, 100, 64, wo2, wh2, R6.mT6⟩
abbrev cQ : Ct := ⟨cmQ, 1, 740, 100, 64, wo2, wh2, R6.mT6⟩

/-- The vectors of a list. -/
noncomputable def chkL (c : Ct) (X : List (List Nat)) (m : Nat) (vs : List Nat) : Bool :=
  vs.all fun v => chkR c X (sz v) v (m + sz v + c.μ) (nth tl [] (m + sz v + c.μ))

def covV (m μ : Nat) (vs : List Nat) : Bool := (List.range 225).all fun v => !Nat.ble (m + sz v + μ) 26 || vs.any (Nat.beq v)

theorem chkL_app {c : Ct} {X : List (List Nat)} {m : Nat} {q r : List Nat} (h : chkL c X m q = true) (h' : chkL c X m r = true) :
    chkL c X m (q ++ r) = true := by unfold chkL at *; rw [List.all_append, h, h']; rfl

theorem chkL_ok {c : Ct} {X : List (List Nat)} {m : Nat} {vs : List Nat} (h : chkL c X m vs = true) (hc : covV m c.μ vs = true) :
    ∀ v < 225, m + sz v + c.μ ≤ 26 → chkR c X (sz v) v (m + sz v + c.μ) (nth tl [] (m + sz v + c.μ)) = true := by
  intro v hv hm
  have h1 := List.all_eq_true.1 hc v (List.mem_range.2 hv)
  rw [Nat.ble_eq_true_of_le hm] at h1
  simp only [Bool.not_true, Bool.false_or, List.any_eq_true, beq_iff] at h1
  obtain ⟨w, hw, rfl⟩ := h1
  exact List.all_eq_true.1 h v hw

end Chess.R5.T.Typ
