import ChessSolve.Drawn.Count
import ChessSolve.Drawn.Stalemate

namespace Chess.Drawn
open Chess.Reg

def area := top.filter fun s => s.val < 44
def darkCells := area.filter dk
def lightCells := area.filter fun s => !dk s
def spare := top.filter fun s => !area.contains s
def value := ways darkCells.length lightCells.length

/-- Empty squares outside the chosen area complete the region inventory. -/
theorem counted : Mny Target value := by
  have h := arrange darkCells lightCells (by decide +kernel) (by decide +kernel)
    (by decide +kernel) floorBoard
  have p : ((darkCells ++ lightCells) ++ spare).Perm top := by decide +kernel
  refine h.mono (Nat.le_refl _) ?_
  intro b t
  refine ⟨fun s hs => t.off s (fun he => hs (p.subset (List.mem_append.mpr (.inl he)))), ?_⟩
  have empty : inventory b spare = List.replicate spare.length 0 := by
    apply List.map_eq_replicate_iff.mpr
    intro s hs
    have a : ∀ x ∈ spare, x ∉ darkCells ++ lightCells ∧ ccod (floorBoard x) x = 0 :=
      by decide +kernel
    rw [t.off s (a s hs).1]
    exact (a s hs).2
  refine (p.symm.map (fun s => ccod (b s) s)).trans ?_
  rw [List.map_append]
  apply (t.perm.append (List.Perm.of_eq empty)).trans
  decide +kernel

/-- The last capture changes only c3, outside the variable squares. -/
theorem recover {a b} (ha : Target a) (hb : Target b) (e : finish a = finish b) : a = b := by
  funext s
  by_cases hs : s = 18
  · subst s
    exact (ha.off 18 (by decide +kernel)).trans (hb.off 18 (by decide +kernel)).symm
  · have h := congrArg (fun p : Position => p.board s) e
    simpa [finish,setSq,hs] using h

/-- Distinct rearrangements yield distinct reachable stalemates. -/
theorem positions : Low.Many value (fun p =>
    Reachable p ∧ ¬ Wins .white p ∧ ¬ Wins .black p ∧ p.board 8 = some ⟨.black,.pawn⟩) := by
  obtain ⟨f,inj,h⟩ := counted
  refine ⟨fun i => finish (f i), fun i j e => inj i j (recover (h i) (h j) e), ?_⟩
  intro i
  have safe := drawn (h i).off (fun _ => (h i).upper)
  refine ⟨(h i).capture,safe .white,safe .black, ?_⟩
  have a : f i 8 = some ⟨.black,.pawn⟩ := (h i).off 8 (by decide +kernel)
  simp [finish,setSq,a]

end Chess.Drawn
