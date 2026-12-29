import ChessBound.LowOpening
import ChessSolve.Won.LowG5

/-! A reachable family with a smothered mate. The g3 square may hold
a white piece. In either case the knight from h5 mates immediately. -/

namespace Chess.Low.Won

/-- The box covers every square at the root of the decision graph. -/
theorem wins {p} (h : Result mask l0 p) : Wins .black p :=
  Chess.Box.box_sound (strict := true) (.node 39 22 none .knight (.knight 22) [])
    mask 7 (by decide +kernel) p (fun z => h.inside z (Classical.em _)) h.turn (by intro e; cases e)

/-- Apply the first table to the opening and retain its injective numbering. -/
theorem counted : Many 105500741981345928394268 (Result mask l0) := by
  have hi := start_inv (l := l0) T_ok (by decide +kernel) images_ok
  have hm := r0 0 _ hi
  exact hm.mono (by decide +kernel) fun _ h => h.1


/-- Our king on h1 excludes the white king on a1. -/
theorem apart {p} (h : Result mask l0 p) : p.board 0 ≠ some ⟨.white, .king⟩ := by
  intro e
  have a := h.inside 0 (Classical.em _)
  rw [e] at a
  revert a
  decide +kernel

end Chess.Low.Won
