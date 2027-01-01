import ChessBound.Few.Two
import ChessSolve.Bare

namespace Chess.Drawn

/-- In the two-man census both sides satisfy the bare king rule. -/
theorem kingsBare (p : Few.Target) (c : Color) : Bare c p.val := by
  obtain ⟨x, y, _, e⟩ := Few.classify p.property.1 p.property.2
  refine ⟨?_, ?_, ?_⟩
  · intro s k h
    rw [← e] at h
    exact Few.onlyKings h
  · rw [← e]
    cases c <;> exact ⟨rfl, rfl⟩
  · intro ht
    have h := (reachable_inv p.property.1).safe
    rwa [ht, Color.opp_opp] at h

/-- The two-king bijection from C9 retains its distinct positions after adding both defences. -/
theorem kings : Low.Many 7224 (fun p => Reachable p ∧ ¬ Wins .white p ∧
    ¬ Wins .black p ∧ p.board 8 ≠ some ⟨.black,.pawn⟩) := by
  obtain ⟨f, hf, _⟩ := Few.enumerate Few.size Few.distinct Few.realise Few.unique Few.complete
  refine ⟨fun i => (f i).val, fun _ _ e => hf (Subtype.ext e), fun i =>
    ⟨(f i).property.1, (kingsBare (f i) .white).not_wins,
      (kingsBare (f i) .black).not_wins, ?_⟩⟩
  intro e
  cases (kingsBare (f i) .black).men 8 .pawn e

end Chess.Drawn
