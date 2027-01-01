import ChessSolve.Game
namespace Chess
theorem wins_swap_colours (c : Color) (p q : Position)
    (hb : ∀ s t : Sq, file t = file s → rank t + rank s = 7 →
      q.board t = (p.board s).map fun m => ⟨m.color.opp, m.kind⟩)
    (ht : q.turn = p.turn.opp)
    (hc : q.castling = ⟨p.castling.bk, p.castling.bq, p.castling.wk, p.castling.wq⟩)
    (he : ∀ t : Sq, q.ep = some t ↔
      ∃ s : Sq, p.ep = some s ∧ file t = file s ∧ rank t + rank s = 7) :
    Wins c.opp q ↔ Wins c p := sorry

theorem wins_mirror_files (c : Color) (p q : Position)
    (hb : ∀ s t : Sq, rank t = rank s → file t + file s = 7 → q.board t = p.board s)
    (ht : q.turn = p.turn)
    (hp : p.castling = ⟨false, false, false, false⟩)
    (hq : q.castling = ⟨false, false, false, false⟩)
    (he : ∀ t : Sq, q.ep = some t ↔
      ∃ s : Sq, p.ep = some s ∧ rank t = rank s ∧ file t + file s = 7) :
    Wins c q ↔ Wins c p := sorry

theorem rook_pawn_corners (c : Color) (k : Sq) (p : Position) (hr : Reachable p)
    (hk : rank k = lastRank c ∧ (file k = 0 ∨ file k = 7))
    (hb : p.board k = some ⟨c.opp, .king⟩)
    (hp : ∃ s : Sq, file s = file k ∧ p.board s = some ⟨c, .pawn⟩)
    (hm : allSq.countP (fun s => (p.board s).isSome) = 3) :
    ¬ Wins .white p ∧ ¬ Wins .black p := sorry
end Chess
