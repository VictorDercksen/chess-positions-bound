import ChessBound.HomePawns.Moves

/-! The order on rook configurations counts an inward move once and
a return twice, independently for each rook. -/
namespace Chess.HomePawns.Bits

def weight (r : RookId) (i : Wing) :=
  if digit r i = 0 then 0 else if digit r i = 2 then 1 else 2
def level (r : RookId) := weight r 0 + weight r 1 + weight r 2 + weight r 3

set_option maxHeartbeats 5000000 in
theorem transition : ∀ r i, digit r i ≠ 0 →
    let q := prev r i
    let a := place q i
    let b := place r i
    level q < level r ∧ base q a = some (rook i) ∧ base q b = none ∧
    base r a = none ∧ base r b = some (rook i) ∧
    slot (owner i) a = true ∧ slot (owner i) b = true ∧ paired a b = true ∧
    newCastling (rights q) ⟨a,b,none⟩ = rights r ∧
    ∀ j, j ≠ i → place q j = place r j := by decide +kernel

theorem Fits.avoid {r t} (h : Fits r t) (i : Wing) (j : Axis) : loc t j ≠ place r i := by
  have f : ∀ r i, base r (place r i) = some (rook i) := by decide +kernel
  intro e
  have a := h.clear j
  rw [e,f] at a
  contradiction

theorem transfer {r t i} (active : digit r i ≠ 0)
    (h : Fits (prev r i) t) (k : Fits r t)
    (old : Visit (pos (prev r i) t (owner i)))
    (safe : danger (board (prev r i) t) (owner i) = false) :
    Visit (pos r t (owner i).opp) := by
  obtain ⟨_,src,dst,cleared,filled,s,d,p,castle,fixed⟩ := transition r i active
  apply update (a := place (prev r i) i) (b := place r i) old
  · simp only [edge,route,pos,safe,off _ _ _ (h.avoid i),off _ _ _ (k.avoid i),
      src,dst,rook,s,d,p]
    simp
  · rw [off _ _ _ (h.avoid i),cleared]
  · rw [off _ _ _ (h.avoid i),off _ _ _ (k.avoid i),src,filled]
  · intro x a b
    have e : base r x = base (prev r i) x := by
      unfold base
      by_cases he : wing x = i
      · rw [he,ite_eq_right a,ite_eq_right b]
      rw [fixed (wing x) he]
    simp only [board,e]
  · exact castle

end Chess.HomePawns.Bits
