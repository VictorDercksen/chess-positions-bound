import ChessBound.Rules
namespace Chess
theorem reachable_rook_pawn_step_card :
    ∃ g : Fin 135743823 → {p : Position // Reachable p ∧
      allSq.countP (fun s => (p.board s).isSome) = 32 ∧
      ∃ h t : Sq, file t = file h ∧ (file h = 0 ∨ file h = 7) ∧
        ((rank h = 1 ∧ rank t = 2) ∨ (rank h = 6 ∧ rank t = 5)) ∧
        (∀ s : Sq, (rank s = 1 ∧ s ≠ h) ∨ (rank h = 1 ∧ s = t) → p.board s = some ⟨.white, .pawn⟩) ∧
        (∀ s : Sq, (rank s = 6 ∧ s ≠ h) ∨ (rank h = 6 ∧ s = t) → p.board s = some ⟨.black, .pawn⟩)},
      Function.Injective g ∧ Function.Surjective g := sorry
end Chess
