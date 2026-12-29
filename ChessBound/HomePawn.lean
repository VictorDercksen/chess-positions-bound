import ChessBound.CheckRule
/-!
# A pawn on its home rank never gives check

In a reachable position no pawn on its home rank attacks the king of the side to move: it did not arrive with the last move, so it attacked the king before.
-/

namespace Chess.DC

/-- No pawn on its home rank attacks the king of the side to move. -/
def HomeOK (p : Position) : Prop :=
  ∀ k x, p.board k = some ⟨p.turn, .king⟩ → p.board x = some ⟨p.turn.opp, .pawn⟩ → rankOf p.turn.opp x = 1 →
    ¬(shift k (1, -fwd p.turn.opp) = some x ∨ shift k (-1, -fwd p.turn.opp) = some x)

theorem home_step {p : Position} {m : Move} (hI : Inv p) (hl : legal p m = true) {k x : Sq}
    (hk : moveBoard p m k = some ⟨p.turn.opp, .king⟩) (hx : moveBoard p m x = some ⟨p.turn, .pawn⟩) (hr : rankOf p.turn x = 1) :
    ¬(shift k (1, -fwd p.turn) = some x ∨ shift k (-1, -fwd p.turn) = some x) := by
  intro ha
  unfold legal at hl
  rw [Bool.and_eq_true] at hl
  obtain ⟨hsh, hd⟩ := shape hI hl.1
  -- a pawn that stood there attacked the king
  have old : ∀ {new out : Sq → Prop}, Delta p.board (moveBoard p m) p.turn new out → new x := by
    intro new out hD
    have h0 := hD.king hI.safe hk
    rcases hD.keep x (by rw [hx]; simp) with h | h
    · exact h
    · rw [attacked_of (by rw [← h]; exact hx) (.inr (.inr (.inl ⟨rfl, ha⟩)))] at h0; cases h0
  -- a pawn move goes at least to the third rank
  have up : ∀ (u v : Int), p.board m.src = some ⟨p.turn, .pawn⟩ → 1 ≤ v → shift m.src (u, v * fwd p.turn) = some m.dst → rankOf p.turn m.dst ≠ 1 := by
    intro u v h1 hv h2
    have := hI.board.pawnRanks _ _ h1
    rw [shift_eq] at h2
    cases ht : p.turn <;> rw [ht] at h2 <;> simp only [rankOf, fwd] at * <;> omega
  cases hsh with
  | plain kd hkd _ _ e =>
    rw [e] at old
    have : x = m.dst := old (delta_mv ..)
    rw [this, e, mv_dst] at hx
    injection hx with hx; injection hx with _ hx
    exact hkd hx
  | push kd hs _ h _ e =>
    rw [e] at old
    have : x = m.dst := old (delta_mv ..)
    exact up 0 1 hs (by omega) (by rw [Int.one_mul]; exact h) (this ▸ hr)
  | double _ hs _ _ _ _ h e =>
    rw [e] at old
    have : x = m.dst := old (delta_mv ..)
    exact up 0 2 hs (by omega) h (this ▸ hr)
  | capture kd _ hs _ h _ e =>
    rw [e] at old
    have : x = m.dst := old (delta_mv ..)
    rcases h with h | h
    · exact up 1 1 hs (by omega) (by rw [Int.one_mul]; exact h) (this ▸ hr)
    · exact up (-1) 1 hs (by omega) (by rw [Int.one_mul]; exact h) (this ▸ hr)
  | enPassant cap hs _ _ h _ e =>
    rw [e] at old
    have : x = m.dst := old (delta_ep ..)
    rcases h with h | h
    · exact up 1 1 hs (by omega) (by rw [Int.one_mul]; exact h) (this ▸ hr)
    · exact up (-1) 1 hs (by omega) (by rw [Int.one_mul]; exact h) (this ▸ hr)
  | castle r t _ _ _ _ _ _ _ _ _ hrd htd e =>
    have hD := delta_castle p.board (s := m.src) p.turn htd hrd
    rw [← e] at hD
    rcases old hD with h | h
    · rw [h, e, mv_ne _ _ hrd.symm htd.symm, mv_dst] at hx; simp at hx
    · rw [h, e, mv_dst] at hx; simp at hx

theorem reachable_home {p : Position} (h : Reachable p) : HomeOK p := by
  cases h with
  | start =>
    intro k x hk _ hr hs
    rw [initial_king k hk] at hs
    have : (rank x : Int) = 0 - fwd initial.turn.opp ∧ initial.turn.opp = .black := by
      refine ⟨?_, rfl⟩
      rcases hs with hs | hs <;> rw [shift_eq] at hs <;> have h1 := hs.2 <;> simp only at h1 <;>
        rw [show ((rank (4 : Sq) : Nat) : Int) = 0 from by decide] at h1 <;> omega
    have hr : rankOf .black x = 1 := hr
    have this : (rank x : Int) = 0 - fwd .black := this.1
    simp only [rankOf, fwd] at this hr
    omega
  | @step p m hp hl =>
    intro k x hk hx hr
    simp only [apply, opp_opp] at hk hx hr ⊢
    exact home_step (reachable_inv hp) hl hk hx hr

end Chess.DC
