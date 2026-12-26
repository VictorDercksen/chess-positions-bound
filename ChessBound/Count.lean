import ChessBound.CountRung1
/-!
# The number of positions satisfying `Inv`
-/

namespace Chess

/-- At most `5276337222093968215195061095136956576829200724` (about 5.28e45) positions satisfy
`Inv`. Uses material (with bishops split by square colour), pawn structure, castling and
en passant geometry, but not king safety. All arithmetic is checked by the kernel. -/
theorem inv_card : ∃ f : {p : Position // Inv p} →
    Fin 5276337222093968215195061095136956576829200724, Function.Injective f :=
  Count.inv_card1.fin

end Chess
