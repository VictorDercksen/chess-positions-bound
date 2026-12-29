import ChessSolve.Won.Knight
import ChessSolve.Won.Double
import ChessSolve.Won.Region.Totals

/-! Two disjoint families. The white king distinguishes their boards. -/
namespace Chess

/-- Add the knight and double-check families, keeping reachability and a winning strategy. -/
theorem reachable_won_card :
    ∃ g : Fin 14326108128307251291488009682236 → {p : Position // Reachable p ∧ ∃ c, Wins c p}, Function.Injective g := by
  have all := Low.Won.counted.add (WonRegion.OA.positions WonRegion.OA.value)
    (S := fun p => Reachable p ∧ Wins .black p)
    (fun _ h k => Low.Won.apart h k.2.2)
    (fun _ h => ⟨h.reach, Low.Won.wins h⟩) (fun _ h => ⟨h.1, h.2.1⟩)
  obtain ⟨f, hf, h⟩ := all
  exact ⟨fun i => ⟨f i, (h i).1, .black, (h i).2⟩,
    fun i j e => hf i j (congrArg Subtype.val e)⟩

end Chess
