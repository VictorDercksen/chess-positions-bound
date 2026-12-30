import ChessBound.HomePawns.Masks

set_option Elab.async false
namespace Chess.HomePawns.Bits
set_option maxRecDepth 10000
set_option maxHeartbeats 80000000

def batch (k : Nat) (i : Fin 27) := Fin.ofNat 81 (27*k+i.val)
def correct (r : RookId) : Bool := pop (rowBits r) == proposed r

theorem totals0 : ∀ i, correct (batch 0 i) = true := by decide +kernel
theorem totals1 : ∀ i, correct (batch 1 i) = true := by decide +kernel
theorem totals2 : ∀ i, correct (batch 2 i) = true := by decide +kernel

theorem totals (r) : pop (rowBits r) = proposed r := by
  have group : ∀ j : RookId, ∃ i : Fin 27,
      j = batch 0 i ∨ j = batch 1 i ∨ j = batch 2 i := by decide +kernel
  obtain ⟨i,h⟩ := group r
  apply beq_iff_eq.mp
  rcases h with rfl|rfl|rfl
  · exact totals0 i
  · exact totals1 i
  · exact totals2 i

end Chess.HomePawns.Bits
