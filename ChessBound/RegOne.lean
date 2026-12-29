import ChessBound.RegSum
import ChessBound.RegZA

/-! The first theorem of the region method: white king a1, black king a8, 14 white and 14 black men. -/

namespace Chess

/-- At least 2.189e34 positions are reachable. -/
theorem reachable_card_lower_region :
    ∃ g : Fin 21894940609163855688761132182836480 → {p : Position // Reachable p}, Function.Injective g :=
  Reg.many_final (Reg.OA.size.pos.mono (by decide) fun _ h => h) fun _ h => h.1

end Chess
