import ChessBound.Few.Board

namespace Chess.Few

/-- Removing both kings decreases the number of men by exactly two. -/
theorem eraseKings {b : Board} {c : Color} {x y : Sq} (hne : x ≠ y)
    (hx : b x = some ⟨c, .king⟩) (hy : b y = some ⟨c.opp, .king⟩) :
    men (setSq (setSq b x none) y none) + 2 = men b := by
  have a := cntP_setSq isM b x none
  have d := cntP_setSq isM (setSq b x none) y none
  rw [hx] at a
  rw [setSq_ne _ _ hne.symm, hy] at d
  simp only [isM, Option.isSome_some, Option.isSome_none, Bool.toNat_true,
    Bool.toNat_false, Nat.add_zero] at a d
  rw [men_eq, men_eq]
  exact (congrArg (· + 1) d).trans a

/-- Every bare board has two men when the two squares differ. -/
theorem two {c : Color} {x y : Sq} (h : x ≠ y) : men (bare c x y).board = 2 := by
  have a := eraseKings h ((current (c := c) x).mpr rfl) ((previous h y).mpr rfl)
  have e : men (setSq (setSq (bare c x y).board x none) y none) = 0 := by
    apply List.countP_eq_zero.mpr
    intro s _
    by_cases hx : s = x <;> by_cases hy : s = y <;> simp [setSq, bare, hx, hy]
  rw [e] at a
  exact a.symm

/-- The invariant supplies a king of each colour. -/
theorem locate {b : Board} (h : BoardInv b) (c : Color) :
    ∃ s, b s = some ⟨c, .king⟩ := by
  have hc : 0 < num b c .king := by
    cases c
    · rw [h.whiteKing]; decide
    · rw [h.blackKing]; decide
  obtain ⟨s, _, hs⟩ := List.countP_pos_iff.mp hc
  exact ⟨s, beq_iff_eq.mp hs⟩

/-- At most two men leave no room for a rook, an en passant pawn or another piece. -/
theorem classify {p : Position} (hr : Reachable p) (hm : men p.board ≤ 2) :
    ∃ x y, far x y = true ∧ bare p.turn x y = p := by
  have inv := reachable_inv hr
  obtain ⟨x, hx⟩ := locate inv.board p.turn
  obtain ⟨y, hy⟩ := locate inv.board p.turn.opp
  have ne : x ≠ y := by
    rintro rfl
    exact opp_ne p.turn (congrArg Piece.color (Option.some.inj (hy.symm.trans hx)))
  have zero : men (setSq (setSq p.board x none) y none) = 0 := by
    have := eraseKings ne hx hy
    omega
  have board : (bare p.turn x y).board = p.board := by
    funext s
    by_cases sx : s = x
    · simp [bare, sx, hx]
    by_cases sy : s = y
    · simp [bare, sy, hy, ne.symm]
    have h := List.countP_eq_zero.mp zero s (mem_allSq s)
    simp [setSq, sx, sy] at h
    simp [bare, sx, sy, h]
  have king : ∀ {s a k}, p.board s = some ⟨a, k⟩ → k = .king := by
    intro s a k hs
    rw [← board] at hs
    exact onlyKings hs
  have nc : p.castling = Low.noC := by
    have wk : p.castling.wk = false := Bool.eq_false_iff.mpr fun h => by
      cases king (inv.castling.wk h).2
    have wq : p.castling.wq = false := Bool.eq_false_iff.mpr fun h => by
      cases king (inv.castling.wq h).2
    have bk : p.castling.bk = false := Bool.eq_false_iff.mpr fun h => by
      cases king (inv.castling.bk h).2
    have bq : p.castling.bq = false := Bool.eq_false_iff.mpr fun h => by
      cases king (inv.castling.bq h).2
    exact show Castling.mk p.castling.wk p.castling.wq p.castling.bk p.castling.bq = _ by
      rw [wk, wq, bk, bq]; rfl
  have ep : p.ep = none := by
    cases e : p.ep with
    | none => rfl
    | some t =>
      obtain ⟨_, _, _, _, _, _, _, _, h, _⟩ := inv.ep t e
      cases king h
  have ha := kingSafe_spec inv.safe hy
  rw [opp_opp, ← board] at ha
  have sep : far x y = true := by
    have ns : step y x ≠ true := fun h => by
      rw [attack.mpr h] at ha
      contradiction
    simp [step, far, ne.symm] at ns
    simp [far]
    omega
  refine ⟨x, y, sep, ?_⟩
  exact show Position.mk (bare p.turn x y).board p.turn Low.noC none =
    Position.mk p.board p.turn p.castling p.ep by rw [board, nc, ep]

end Chess.Few
