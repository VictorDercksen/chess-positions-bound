import ChessBound.Rules
namespace Chess
theorem reachable_home_pawns_31_card :
    ∃ g : Fin 1181722528 → {p : Position // Reachable p ∧
      allSq.countP (fun s => (p.board s).isSome) = 31 ∧
      (∀ s : Sq, rank s = 1 → p.board s = some ⟨.white, .pawn⟩) ∧
      (∀ s : Sq, rank s = 6 → p.board s = some ⟨.black, .pawn⟩)},
      Function.Injective g ∧ Function.Surjective g := sorry
end Chess
