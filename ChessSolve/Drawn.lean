import ChessSolve.Drawn.Kings

namespace Chess

/-- At least 7,224 distinct reachable positions admit no forced mate by either colour. -/
theorem reachable_draw_card :
    ∃ g : Fin 7224 → {p : Position // Reachable p ∧ ¬ Wins .white p ∧ ¬ Wins .black p}, Function.Injective g :=
  Drawn.kings

end Chess
