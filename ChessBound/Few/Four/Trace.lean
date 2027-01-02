import ChessBound.Few.Four.Double

namespace Chess.Few.Four
open Three

variable {l : Pair} {w b t : Sq} {u : Position}

/-- The enemy king could not already be in check before the recorded double step. -/
theorem homeSafe (hr : Reachable u) (he : u.ep = some t) {p : Sq}
    (a : shift p (0,fwd u.turn.opp) = some t) (hb : u.board b = some ⟨u.turn,.king⟩) :
    pawnCheck u.turn.opp p b = false := by
  cases hr with
  | start => cases he
  | @step v m rv leg =>
    change newEp v m = _ at he
    unfold newEp at he
    split at he
    case isFalse => cases he
    rename_i cond
    simp only [Bool.and_eq_true,beq_iff_eq] at cond
    simp only [apply,opp_opp] at a hb ⊢
    have eq : p = m.src := by
      rw [shift_eq] at a he
      apply sq_ext <;> omega
    subst p
    have inv := reachable_inv rv
    have h := Three.last inv leg
    obtain ⟨k,hd⟩ := h.dst
    have ne : b ≠ m.dst := by
      intro e
      rw [e,hd] at hb
      exact opp_ne v.turn (congrArg Piece.color (Option.some.inj hb.symm))
    exact no_check (f := v.board) inv.safe (h.keep hb ne (by simp)) cond.1.1

/-- The four named pieces exhaust the board and leave no castling rook. -/
theorem exhaust (h : Fit l w b) (n : men u.board ≤ 4) (cr : CastlingInv u)
    (hw : u.board w = some ⟨l.c,.king⟩) (hb : u.board b = some ⟨l.c.opp,.king⟩)
    (hp : u.board l.p = some ⟨l.c,.pawn⟩) (hq : u.board l.q = some ⟨l.c.opp,.pawn⟩) :
    u.board = board l w b ∧ u.castling = Low.noC := by
  let f := setSq (setSq u.board w none) b none
  have a : men f + 2 = men u.board := eraseKings h.wb hw hb
  have g : f l.p = some ⟨l.c,.pawn⟩ := by simp [f,setSq,h.wp.symm,h.bp.symm,hp]
  have j : f l.q = some ⟨l.c.opp,.pawn⟩ := by simp [f,setSq,h.wq.symm,h.bq.symm,hq]
  have z : men (setSq (setSq f l.p none) l.q none) = 0 := by
    have x := cntP_setSq isM f l.p none
    have y := cntP_setSq isM (setSq f l.p none) l.q none
    rw [g] at x
    rw [setSq_ne _ _ h.pq.symm,j] at y
    simp only [← men_eq,isM,Option.isSome_some,Option.isSome_none,
      Bool.toNat_true,Bool.toNat_false] at x y
    omega
  have eq : u.board = board l w b := by
    funext i
    by_cases x : i = w
    · rw [x,hw,h.first]
    by_cases y : i = b
    · rw [y,hb,h.second]
    by_cases p : i = l.p
    · rw [p,hp,h.pawn]
    by_cases q : i = l.q
    · rw [q,hq,otherPawn]
    have e := List.countP_eq_zero.mp z i (mem_allSq i)
    simp [f,setSq,x,y,p,q] at e
    simp [board,setSq,bare,x,y,p,q,e]
  have nr {s : Sq} {c : Color} (e : u.board s = some ⟨c,.rook⟩) : False := by
    rw [eq] at e
    simpa using occupants e
  have wk := Bool.eq_false_iff.mpr (fun a => nr (cr.wk a).2)
  have wq := Bool.eq_false_iff.mpr (fun a => nr (cr.wq a).2)
  have bk := Bool.eq_false_iff.mpr (fun a => nr (cr.bk a).2)
  have bq := Bool.eq_false_iff.mpr (fun a => nr (cr.bq a).2)
  exact ⟨eq,show Castling.mk u.castling.wk u.castling.wq u.castling.bk u.castling.bq = _
    by rw [wk,wq,bk,bq]; rfl⟩

/-- Recover an en passant key from any reachable position with at most four men. -/
theorem trace (hr : Reachable u) (n : men u.board ≤ 4) (he : u.ep = some t) :
    ∃ l w b, valid l = true ∧ Has (mask l) w b ∧ target l w b = u := by
  have inv := reachable_inv hr
  obtain ⟨w,hw⟩ := locate inv.board u.turn.opp
  obtain ⟨b,hb⟩ := locate inv.board u.turn
  obtain ⟨free,p,d,q,r,a,g,em,hp,adj,hq⟩ := inv.ep t he
  let l : Pair := ⟨u.turn.opp,p,q⟩
  obtain ⟨e1,e2⟩ := squares r a g q
  have mt : mid l = t := e1
  have ld : land l = d := e2
  have v : valid l = true := by
    simp only [valid,mt,ld,Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true]
    exact ⟨⟨⟨r,a⟩,g⟩,adj⟩
  have sep : far w b = true := by have h := separate inv.safe hw hb; simp [far] at *; omega
  have wp : w ≠ p := by intro e; rw [e,em] at hw; contradiction
  have bp : b ≠ p := by intro e; rw [e,em] at hb; contradiction
  have wq : w ≠ q := by intro e; rw [e,hq] at hw; simp at hw
  have bq : b ≠ q := by intro e; rw [e,hq] at hb; cases hb
  have f : Fit l w b := ⟨sep,(paths v).1,wp,bp,wq,bq⟩
  have wm : w ≠ mid l := by rw [mt]; intro e; rw [e,free] at hw; contradiction
  have bm : b ≠ mid l := by rw [mt]; intro e; rw [e,free] at hb; contradiction
  have wl : w ≠ land l := by rw [ld]; intro e; rw [e,hp] at hw; cases hw
  have bl : b ≠ land l := by rw [ld]; intro e; rw [e,hp] at hb; simp at hb
  have h : Fit (after l) w b := ⟨sep,(paths v).2.2.2.2.1,wl,bl,wq,bq⟩
  have c : Clear l w b := by
    refine ⟨homeSafe hr he a hb,?_⟩
    simp only [l,opp_opp]
    exact no_check (f := u.board) inv.safe hw hq
  refine ⟨l,w,b,v,(mask_iff v).mpr ⟨⟨f,c⟩,⟨wm,bm⟩,wl,bl⟩,?_⟩
  have tc : l.c.opp = u.turn := opp_opp _
  obtain ⟨eq,cr⟩ := exhaust h n inv.castling hw (by change u.board b = some ⟨l.c.opp,_⟩; rw [tc,hb])
    (by change u.board (land l) = _; rw [ld]; exact hp)
    (by change u.board q = some ⟨l.c.opp,_⟩; rw [tc,hq])
  unfold target
  rw [← eq,← cr,tc,mt,← he]

end Chess.Few.Four
