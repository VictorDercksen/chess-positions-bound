import ChessBound.CountRung2
/-!
# The number of positions satisfying `Inv`, using king safety
-/

namespace Chess

/-- At most `1460868971982229059776892288107090760808024762` (about 1.46e45) positions satisfy
`Inv`. For positions without castling rights and en passant target this uses that the king of the
side not to move is not attacked. All arithmetic is checked by the kernel. -/
theorem inv_card_safe : ∃ f : {p : Position // Inv p} →
    Fin 1460868971982229059776892288107090760808024762, Function.Injective f :=
  Count.inv_card2.fin

end Chess
