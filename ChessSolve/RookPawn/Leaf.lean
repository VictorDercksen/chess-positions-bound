import ChessSolve.RookPawn.Defense

namespace Chess.RookPawn

/-- Find the white pieces, then compare the entire position, including
castling rights and en passant, with the three-man corner pattern. -/
def test (p : FPos) : Bool :=
  match allSq.find? (fun s => p.arr[s.val] == some ⟨.white,.king⟩),
        pawns.find? (fun s => p.arr[s.val] == some ⟨.white,.pawn⟩) with
  | some w, some a => apart w 56 && w != a &&
      decide (p = FPos.of (pos w a 56 p.turn))
  | _, _ => false

/-- Every accepted input is in the safe set, with no reachability hypothesis. -/
theorem test_ok (p : FPos) (h : test p = true) : Holds p.pos := by
  unfold test at h
  split at h
  · rename_i w a _ ha
    have ha' := List.mem_of_find?_eq_some ha
    have ne : ∀ s : Sq, s ∈ pawns → s ≠ 56 := by decide +kernel
    simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at h
    refine .inr ⟨w,a,56,⟨ha',by decide,ne _ ha',h.1.2,h.1.1,by intro _ e; cases e⟩,?_⟩
    exact (congrArg FPos.pos h.2).trans (FPos.pos_of _)
  · cases h

/-- Close a Black certificate when the defence reaches a8. -/
def leaf : Leaf .black := ⟨test, Holds, safe, test_ok⟩

/-- The executable test excludes a forced White win. -/
theorem leaf_sound (p : FPos) (h : leaf.test p = true) : ¬ Wins .white p.pos :=
  fun win => leaf.safe.not_wins win (leaf.ok p h)

end Chess.RookPawn
