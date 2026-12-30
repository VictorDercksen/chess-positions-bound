import ChessBound.HomePawns.Blocked

/-! Filter the index space by proved necessary conditions. No forward
closure check is needed if all survivors have decreasing parent chains. -/
namespace Chess.HomePawns

def Candidate (i : Index) : Prop :=
  Clear (unpack i) ∧
  danger (position i).board (position i).turn.opp = false ∧
  both (position i) = false ∧ i ∉ blocked

/-- The filter cannot discard any position in the graph. -/
theorem Seen.candidate {i : Index} (h : Seen i) : Candidate i := by
  obtain ⟨ok, hp, hd⟩ := (seen_iff i).mp h
  exact ⟨ok, previously_safe hp hd, no_double hp hd, fun mem => blocked_unseen mem h⟩

/-- Sufficiency needs only one strictly earlier witness per surviving
non-root index, even if the witness is not on a shortest path. -/
theorem ranked_of_parents {distance : Index → Nat}
    (earlier : ∀ i, Candidate i → i ≠ root →
      ∃ j m, Candidate j ∧ arc j m = true ∧ child j m = i ∧ distance j < distance i) :
    Ranked Candidate distance := by
  refine ⟨Seen.start.candidate, ?_, earlier⟩
  intro i m hi e
  exact (Seen.step (seen_of_parents earlier i hi) e).candidate

end Chess.HomePawns
