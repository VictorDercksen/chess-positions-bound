import ChessBound.LowData
import ChessBound.LowOpenA
import ChessBound.LowOpenB
import ChessBound.LowOpenC
import ChessBound.LowOpenD

/-! The four images of the first position are reachable, with both parities. -/

namespace Chess.Low

theorem images_ok : ∀ g : Sym, ∃ n n', imageOK T K0 (2 ^ 24 - 1) g n n' = true ∧
    Reachable (dec n) ∧ Reachable (dec n') := by
  rintro ⟨f, r⟩
  cases f <;> cases r
  · exact ⟨posA18, posA17, by decide +kernel, reachA18, reachA17⟩
  · exact ⟨posB16, posB17, by decide +kernel, reachB16, reachB17⟩
  · exact ⟨posC17, posC16, by decide +kernel, reachC17, reachC16⟩
  · exact ⟨posD13, posD14, by decide +kernel, reachD13, reachD14⟩

end Chess.Low
