import ChessBound.HomePawns.Geometry

/-! C10, milestone one. A move inside the dense class is a quiet knight
move or a one-square rook move inside its original wing. -/
namespace Chess.HomePawns

private theorem pawn_home {b : Board} {s : Sq} {c : Color}
    (hb : Layout b) (hs : b s = some ⟨c,.pawn⟩) : rank s = pawnRank c := by
  have test : ∀ a : Color, ∀ x : Sq, wall x = some ⟨a,.pawn⟩ → rank x = pawnRank a := by
    intro a; cases a <;> decide +kernel
  cases e : wall s with
  | none => have := hb.free s _ e hs; contradiction
  | some q =>
    have := (hb.fixed s q e).symm.trans hs
    cases this
    exact test _ _ e

/-- The mover starts on a free square even if the position was reached by a long game. -/
private theorem mobile_source {p : Position} {m : Move} {k : Kind} (hb : Layout p.board)
    (hl : pseudoLegal p m) (hs : p.board m.src = some ⟨p.turn,k⟩)
    (hk : k ≠ .pawn) (hd : p.board m.dst = none) :
    wall m.src = none ∧ mobile m.src ⟨p.turn,k⟩ = true := by
  cases e : wall m.src with
  | none => exact ⟨rfl, hb.free _ _ e hs⟩
  | some q =>
    have := (hb.fixed _ _ e).symm.trans hs
    cases this
    exact False.elim (stuck e (hb.vacant hd) (possible hb hl hs hk))

structure Quiet (p : Position) (m : Move) : Prop where
  empty : p.board m.dst = none
  promo : m.promo = none
  move : ∃ k, p.board m.src = some ⟨p.turn,k⟩ ∧
    moveBoard p m = mv p.board m.src m.dst ⟨p.turn,k⟩ ∧
    ((k = .knight ∧ knightDirs.any (fun d => shift m.src d == some m.dst) = true) ∨
     (k = .rook ∧ slot p.turn m.src = true ∧ slot p.turn m.dst = true ∧
       paired m.src m.dst = true))

private theorem advance {p : Position} {m : Move} (hp : Reachable p) (hl : legal p m)
    (h : Dense (apply p m)) (hb : Layout p.board) :
    Quiet p m ∧ Layout (apply p m).board := by
  have pre := no_return hp hl h
  have pop : men (moveBoard p m) = 32 := h.1
  have after : Home (moveBoard p m) := h.2
  simp only [legal, Bool.and_eq_true] at hl
  obtain ⟨sh, hd⟩ := shape (reachable_inv hp) hl.1
  have ne := sh.ne hd
  have pawn : p.board m.src = some ⟨p.turn,.pawn⟩ → moveBoard p m m.src = none → False := by
    intro hs gone
    rw [after _ _ (pawn_home hb hs)] at gone
    contradiction
  cases sh with
  | push _ hs _ _ _ e | double _ hs _ _ _ _ _ e | capture _ _ hs _ _ _ e | enPassant _ hs _ _ _ _ e =>
    exact False.elim (pawn hs (by rw [e, mv_src _ _ ne]))
  | castle _ _ hs empty _ _ _ _ _ _ _ _ _ _ =>
    have bad := (mobile_source hb hl.1 hs (by decide) empty).2
    contradiction
  | plain k hk hs _ e =>
    have he : p.board m.dst = none := by
      have count := mv_men (q := ⟨p.turn,k⟩) (show (p.board m.src).isSome by rw [hs]; rfl) ne
      rw [← e, pre.1, pop] at count
      cases dst : p.board m.dst with
      | none => rfl
      | some q => simp [dst] at count
    obtain ⟨fs, allowed⟩ := mobile_source hb hl.1 hs hk he
    have fd := hb.vacant he
    have tr := possible hb hl.1 hs hk
    have hpmo : m.promo = none := by
      have a := hl.1
      unfold pseudoLegal at a
      rw [hs] at a
      cases k <;> simp only [Bool.and_eq_true, beq_iff_eq] at a
      · contradiction
      all_goals exact a.2.1
    simp only [mobile, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at allowed
    constructor
    · refine ⟨he, hpmo, k, hs, e, ?_⟩
      rcases allowed with rfl | ⟨rfl, slotSrc⟩
      · exact .inl ⟨rfl, tr⟩
      · exact .inr ⟨rfl, slotSrc, rook_step slotSrc fd tr⟩
    · change Layout (moveBoard p m)
      rw [e]
      constructor
      · intro x q hx
        have xs : x ≠ m.src := by rintro rfl; rw [fs] at hx; contradiction
        have xd : x ≠ m.dst := by rintro rfl; rw [fd] at hx; contradiction
        rw [mv_ne _ _ xs xd]
        exact hb.fixed x q hx
      · intro x q hx hq
        by_cases xd : x = m.dst
        · subst x
          rw [mv_dst] at hq
          cases hq
          rcases allowed with rfl | ⟨rfl, slotSrc⟩
          · rfl
          · simp [mobile, (rook_step slotSrc fd tr).1]
        by_cases xs : x = m.src
        · rw [xs, mv_src _ _ ne] at hq; contradiction
        rw [mv_ne _ _ xs xd] at hq
        exact hb.free x q hx hq

/-- Every reachable dense board has all 24 fixed men and only mobile men elsewhere. -/
theorem layout {p : Position} (hp : Reachable p) (h : Dense p) : Layout p.board := by
  induction hp with
  | start => exact start
  | step hp hl ih => exact (advance hp hl h (ih (no_return hp hl h))).2

/-- Every move into the class is quiet and neither castles nor sets an ep target. -/
theorem classify {p : Position} {m : Move} (hp : Reachable p) (hl : legal p m)
    (h : Dense (apply p m)) :
    Dense p ∧ Quiet p m ∧ isCastle p m = false ∧ p.ep = none ∧ (apply p m).ep = none := by
  have pre := no_return hp hl h
  have hb := layout hp pre
  exact ⟨pre, (advance hp hl h hb).1, no_castle hb m, no_ep hp pre.2,
    no_ep (.step hp hl) h.2⟩


/-- Occupation on dark squares, including the 24 fixed men. -/
def darkCount (b : Board) : Nat :=
  cntP (fun s a => isDark s && a.isSome) b

private theorem flip {p : Position} {m : Move} (h : Quiet p m) :
    isDark m.src ≠ isDark m.dst := by
  obtain ⟨_, _, _, ⟨_, knight⟩ | ⟨_, _, _, rook⟩⟩ := h.move
  · have test : ∀ s : Sq, knightDirs.all (fun d =>
        (shift s d).all (fun t => isDark s != isDark t)) = true := by decide +kernel
    obtain ⟨d, mem, hit⟩ := List.any_eq_true.mp knight
    have ok := List.all_eq_true.mp (test m.src) d mem
    rw [beq_iff_eq] at hit
    simpa [hit] using ok
  · have test : ∀ s : Sq, ∀ t : Sq, paired s t = true → isDark s ≠ isDark t := by
      decide +kernel
    exact test _ _ rook

/-- In this class the placement determines the turn (T4 in research/exact). -/
theorem parity {p : Position} (hp : Reachable p) (h : Dense p) :
    darkCount p.board % 2 = (p.turn == .black).toNat := by
  induction hp with
  | start => decide +kernel
  | @step p m hp hl ih =>
    obtain ⟨pre, q, _⟩ := classify hp hl h
    specialize ih pre
    obtain ⟨k, hs, board, _⟩ := q.move
    have f := flip q
    have ne : m.src ≠ m.dst := fun e => f (congrArg isDark e)
    have changeCount := cntP_mv (fun s a => isDark s && a.isSome)
      (by simp) p.board ⟨p.turn,k⟩ ne
    rw [hs, q.empty] at changeCount
    change darkCount (moveBoard p m) % 2 = (p.turn.opp == .black).toNat
    rw [board]
    unfold darkCount at ih ⊢
    cases c : p.turn <;> cases a : isDark m.src <;> cases b : isDark m.dst <;>
      simp [a, b, c, Color.opp, show (Color.white == Color.black) = false from rfl] at f changeCount ih ⊢ <;> omega
end Chess.HomePawns
