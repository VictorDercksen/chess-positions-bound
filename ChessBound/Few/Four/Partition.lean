import ChessBound.Few.Four.EnPassant
import ChessBound.SplitCount.Classes

/-! Attach the en passant row without changing the accepted M2 statement. -/
namespace Chess.Few.Four
open SplitCount

def Known (p : Position) := men p.board ≤ 3 ∨ (men p.board ≤ 4 ∧ p.ep ≠ none)
def Remaining (p : Position) := men p.board = 4 ∧ p.ep = none

/-- With a target there are two kings and two pawns, hence exactly four men. -/
theorem four_of_ep {p : Position} (hr : Reachable p) (h : men p.board ≤ 4)
    (ep : p.ep ≠ none) : men p.board = 4 := by
  obtain ⟨t,e⟩ := Option.ne_none_iff_exists'.mp ep
  obtain ⟨l,w,b,v,bit,rfl⟩ := trace hr h e
  exact (finalFit v bit).count

/-- Add the accepted sparse count once, with no overlap at three men. -/
theorem subtotal (small : Exact (fun p => Reachable p ∧ men p.board ≤ 3) 3895474) :
    Exact (fun p => Reachable p ∧ Known p) 3980206 := by
  apply reachable_split_exact Known (fun p => men p.board ≤ 3) 3895474 84732
  · have e : (fun p => Reachable p ∧ Known p ∧ men p.board ≤ 3) =
        (fun p => Reachable p ∧ men p.board ≤ 3) := by
      funext p
      exact propext ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,.inl h.2,h.2⟩⟩
    change Exact _ _
    rw [e]
    exact small
  · have e : (fun p => Reachable p ∧ Known p ∧ ¬ men p.board ≤ 3) =
        (fun p => Reachable p ∧ men p.board ≤ 4 ∧ p.ep ≠ none) := by
      funext p
      apply propext
      constructor
      · exact fun h => ⟨h.1,Or.resolve_left h.2.1 h.2.2⟩
      · rintro ⟨hr,h,g⟩
        have := four_of_ep hr h g
        exact ⟨hr,.inr ⟨h,g⟩,by omega⟩
    change Exact _ _
    rw [e]
    exact ep_card

/-- What remains to reach K = 4 is precisely the row without a target. -/
theorem assemble {n : Nat} (small : Exact (fun p => Reachable p ∧ men p.board ≤ 3) 3895474)
    (rest : Exact (fun p => Reachable p ∧ Remaining p) n) :
    Exact (fun p => Reachable p ∧ men p.board ≤ 4) (3980206 + n) := by
  have a (p : Position) : (men p.board ≤ 4 ∧ Known p) ↔ Known p := by
    unfold Known
    exact ⟨And.right,fun h => ⟨by rcases h with h|h; omega; exact h.1,h⟩⟩
  have b (p : Position) : (men p.board ≤ 4 ∧ ¬ Known p) ↔ Remaining p := by
    unfold Known Remaining
    by_cases e : p.ep = none <;> simp [e] <;> omega
  have left : (fun p => Reachable p ∧ men p.board ≤ 4 ∧ Known p) =
      (fun p => Reachable p ∧ Known p) := funext fun p => propext (and_congr_right (fun _ => a p))
  have right : (fun p => Reachable p ∧ men p.board ≤ 4 ∧ ¬ Known p) =
      (fun p => Reachable p ∧ Remaining p) := funext fun p => propext (and_congr_right (fun _ => b p))
  apply reachable_split_exact (fun p => men p.board ≤ 4) Known 3980206 n
  · change Exact _ _
    rw [left]
    exact subtotal small
  · change Exact _ _
    rw [right]
    exact rest

end Chess.Few.Four
