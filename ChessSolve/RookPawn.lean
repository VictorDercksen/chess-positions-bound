import ChessSolve.RookPawn.Example

/-! A corner defence against a lone white a-pawn, for either side to move. -/
namespace Chess
namespace RookPawn
open Box

/-- Three distinct occupied squares exhaust a board with three men. -/
theorem placement {p : Position} {w a : Sq}
    (hw : p.board w = some ⟨.white,.king⟩)
    (ha : p.board a = some ⟨.white,.pawn⟩)
    (hb : p.board 56 = some ⟨.black,.king⟩) (hm : men p.board = 3) :
    p.board = board w a 56 := by
  have wa : w ≠ a := by intro e; subst w; rw [hw] at ha; cases ha
  have wb : w ≠ 56 := by intro e; subst w; rw [hw] at hb; cases hb
  have ab : a ≠ 56 := by intro e; subst a; rw [ha] at hb; cases hb
  funext t
  unfold board
  split
  · subst t; exact hb
  split
  · subst t; exact ha
  split
  · subst t; exact hw
  cases ht : p.board t with
  | none => rfl
  | some q =>
    have nd : [t,w,a,(56 : Sq)].Nodup := by simp_all
    have le := nd.length_le_of_subset (l₂ := allSq.filter fun s => (p.board s).isSome) (by
      intro s hs
      refine List.mem_filter.mpr ⟨mem_allSq s, ?_⟩
      simp at hs
      rcases hs with rfl | rfl | rfl | rfl <;> simp [ht,hw,ha,hb])
    rw [← List.countP_eq_length_filter] at le
    change 4 ≤ men p.board at le
    omega

/-- None of the four castling rights or an en passant target can survive. -/
theorem flags {p : Position} {w a : Sq} (hi : Inv p) (e : p.board = board w a 56) :
    p = pos w a 56 p.turn := by
  have nr : ∀ s c, p.board s ≠ some ⟨c,.rook⟩ := by
    intro s c
    rw [e]
    unfold board
    repeat' split
    all_goals simp
  have wk := Bool.eq_false_iff.mpr (fun h => nr _ _ (hi.castling.wk h).2)
  have wq := Bool.eq_false_iff.mpr (fun h => nr _ _ (hi.castling.wq h).2)
  have bk := Bool.eq_false_iff.mpr (fun h => nr _ _ (hi.castling.bk h).2)
  have bq := Bool.eq_false_iff.mpr (fun h => nr _ _ (hi.castling.bq h).2)
  have ep : p.ep = none := by
    cases ht : p.ep with
    | none => rfl
    | some t =>
      obtain ⟨_,_,x,y,_,_,_,_,hx,_,hy⟩ := hi.ep t ht
      rw [e] at hx hy
      cases hc : p.turn with
      | white => rw [hc] at hx; exact (noEnemyPawn _ _ _ x hx).elim
      | black => rw [hc] at hy; exact (noEnemyPawn _ _ _ y hy).elim
  change Position.mk p.board p.turn
    ⟨p.castling.wk,p.castling.wq,p.castling.bk,p.castling.bq⟩ p.ep = _
  rw [e,wk,wq,bk,bq,ep]
  rfl

/-- The reachability invariant separates the kings whichever side just moved. -/
theorem separated {p : Position} {w : Sq} (hi : Inv p)
    (hw : p.board w = some ⟨.white,.king⟩)
    (hb : p.board 56 = some ⟨.black,.king⟩) : apart w 56 = true := by
  refine apart_iff.mpr ⟨(by intro e; subst w; rw [hw] at hb; cases hb), ?_⟩
  intro adj
  have hs := hi.safe
  cases ht : p.turn <;> rw [ht] at hs
  · exact Bool.noConfusion ((kingSafe_spec hs hb).symm.trans (attacked_king adj hw))
  · exact Bool.noConfusion ((kingSafe_spec hs hw).symm.trans (attacked_king (kgT_symm _ _ adj) hb))

end RookPawn
open RookPawn

/-- Black can hold a8 against any reachable king and lone white a-pawn. -/
theorem rook_pawn_corner (p : Position) (hr : Reachable p)
    (hb : p.board 56 = some ⟨.black, .king⟩)
    (hp : ∃ s : Sq, file s = 0 ∧ p.board s = some ⟨.white, .pawn⟩)
    (hm : allSq.countP (fun s => (p.board s).isSome) = 3) :
    ¬ Wins .white p ∧ ¬ Wins .black p := by
  have hi := reachable_inv hr
  obtain ⟨a,hf,ha⟩ := hp
  have posK : 0 < num p.board .white .king := by rw [hi.board.whiteKing]; decide
  obtain ⟨w,_,hw⟩ := List.countP_pos_iff.mp posK
  have hw : p.board w = some ⟨.white,.king⟩ := beq_iff_eq.mp hw
  have e := placement hw ha hb hm
  have eq := flags hi e
  have allowed : ∀ s : Sq, file s = 0 → 1 ≤ rank s ∧ rank s ≤ 6 → s ∈ pawns := by
    decide +kernel
  have zone : Zone w a 56 p.turn :=
    ⟨allowed a hf (hi.board.pawnRanks a .white ha), by decide,
      (by intro h; subst a; rw [ha] at hb; cases hb),
      (by intro h; subst w; rw [hw] at ha; cases ha),
      separated hi hw hb, by intro _ h; cases h⟩
  constructor
  · exact fun win => RookPawn.safe.not_wins win (.inr ⟨w,a,56,zone,eq⟩)
  · apply Bare.not_wins
    refine ⟨?_, by rw [eq]; exact ⟨rfl,rfl⟩, ?_⟩
    · intro s k hs
      rw [e] at hs
      unfold board at hs
      repeat' split at hs
      all_goals simp at hs
      exact hs.symm
    · intro ht
      have hs := hi.safe
      rw [ht] at hs
      exact hs

end Chess
