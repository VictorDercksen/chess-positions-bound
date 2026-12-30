import ChessBound.SplitCount.Basic

/-! A finite test of the same join used for lower and exact counts. -/
namespace Chess.SplitCount.Tiny

-- Five elements in the parent and one outside. The two tests overlap at 2.
abbrev Parent (i : Fin 6) := i.val < 5
abbrev X (i : Fin 6) := i.val < 3
abbrev Y (i : Fin 6) := 2 ≤ i.val ∧ i.val < 4

-- Repeat X inside the positive child. Its negative child has size zero.
def first (i : Fin 3) : {x // True ∧ (Parent x ∧ X x) ∧ X x} :=
  ⟨i.castAdd 3, trivial, ⟨Nat.lt_trans i.isLt (by decide), i.isLt⟩, i.isLt⟩

def empty : Fin 0 → {x // True ∧ (Parent x ∧ X x) ∧ ¬ X x} := Fin.elim0

/-- The repeated test has no negative witnesses. -/
theorem repeated_empty (i : Fin 6) : ¬ ((Parent i ∧ X i) ∧ ¬ X i) :=
  fun h => h.2 h.1.2

-- Split the negative child of X by Y. Keep the element outside both tests.
def second (_ : Fin 1) : {x // True ∧ (Parent x ∧ ¬ X x) ∧ Y x} := ⟨3, by decide⟩
def rest (_ : Fin 1) : {x // True ∧ (Parent x ∧ ¬ X x) ∧ ¬ Y x} := ⟨4, by decide⟩

def enumerate : Fin ((3 + 0) + (1 + 1)) → {x // True ∧ Parent x} :=
  join (join first empty) (join second rest)

def direct (P : Fin 6 → Prop) [DecidablePred P] :=
  (List.finRange 6).filter fun i => decide (Parent i ∧ P i)

/-- Joining the leaves reproduces the direct enumeration, including the remainder. -/
theorem enumeration :
    ((List.finRange 5).map fun i => (enumerate i).val) = direct (fun _ => True) := by
  decide +kernel

/-- The disjoint sum matches the union and the full sum matches the parent. -/
theorem split_counts :
    direct (fun i => X i ∨ Y i) = [0, 1, 2, 3] ∧
    (3 + 0) + 1 = (direct (fun i => X i ∨ Y i)).length ∧
    (3 + 0) + (1 + 1) = (direct (fun _ => True)).length := by
  decide +kernel

/-- Adding raw overlapping counts or nested cumulative counts overstates the union. -/
theorem double_count :
    direct (fun i => X i ∧ Y i) = [2] ∧
    (direct X).length + (direct Y).length = 5 ∧
    (direct X).length + (direct (fun i => X i ∨ Y i)).length = 7 := by
  decide +kernel

end Chess.SplitCount.Tiny
