import ChessBound.Few.Last
import ChessBound.Few.Undo

namespace Chess.Few.Three

variable {f g : Board} {c : Color} {s d w b p : Sq} {k : Kind} {l : Layer}

theorem Last.dst (h : Last f g c s d) : ∃ k, g d = some ⟨c,k⟩ := by
  cases h with
  | walk _ _ e | piece _ _ _ _ _ _ e => rw [e]; exact ⟨_,mv_dst ..⟩
  | pawn _ _ _ _ hd _ _ | castle _ _ hd _ _ => exact ⟨_,hd⟩

theorem Last.keep (h : Last f g c s d) {x : Sq} {a : Piece}
    (ha : g x = some a) (ne : x ≠ d) (nr : a ≠ ⟨c,.rook⟩) : f x = some a := by
  have hn : g x ≠ none := by simp [ha]
  cases h with
  | walk _ _ e | piece _ _ _ _ _ _ e =>
    rw [e] at hn ha
    exact (mv_old hn ne).2.symm.trans ha
  | pawn _ _ _ _ _ _ keep => exact (keep x ne hn).symm.trans ha
  | castle t _ _ ht keep =>
    have nt : x ≠ t := by rintro rfl; exact nr (Option.some.inj (ha.symm.trans ht))
    exact (keep x ne nt hn).symm.trans ha

theorem slide_source (hw : f w = some ⟨c,.king⟩) (hb : f b = some ⟨c.opp,.king⟩)
    (hs : f s = some ⟨c,k⟩) (nk : k ≠ .king) (ne : s ≠ p) (geo : check f c k s p = true) :
    couldSlide c k w b p s = true := by
  have sw : s ≠ w := by
    rintro rfl
    exact nk (congrArg Piece.kind (Option.some.inj (hs.symm.trans hw)))
  have sb : s ≠ b := by
    rintro rfl
    exact nk (congrArg Piece.kind (Option.some.inj (hs.symm.trans hb)))
  simp only [couldSlide,Bool.and_eq_true,bne_iff_ne]
  refine ⟨⟨⟨sw,sb⟩,ne⟩,mono_check ?_ geo⟩
  intro i hi
  have iw : i ≠ w := by rintro rfl; simp [hi] at hw
  have ib : i ≠ b := by rintro rfl; simp [hi] at hb
  simp [wall,iw,ib]

theorem full_check (f : Board) (h : check Low.full c k b p = true) :
    check f c k b p = true :=
  mono_check (by simp [Low.full]) h

theorem bishopPrev {q : Position} (hr : Reachable q) (turn : q.turn = c.opp)
    (hw : q.board w = some ⟨c,.king⟩) (hb : q.board b = some ⟨c.opp,.king⟩)
    (hp : q.board p = some ⟨c,.bishop⟩) (hl : rank p ≠ lastRank c)
    (hc : check Low.full c .bishop b p = true) :
    (allSq.any (couldSlide c .bishop w b p)) = true := by
  have atk (a : Board) (h : a p = some ⟨c,.bishop⟩) : atkFrom a c b p = true := by
    rw [from_eq _ h]
    exact full_check a hc
  cases hr with
  | start =>
    cases c with
    | white => cases turn
    | black =>
      have ha := mem_checkers.mpr (atk _ hp)
      rw [initial_king b hb,no_check_initial] at ha
      cases ha
  | @step q m hq leg =>
    have inv := reachable_inv hq
    have safe := inv.safe
    have lastMove := last inv leg
    change q.turn.opp = c.opp at turn
    have eq : q.turn = c := by simpa only [opp_opp] using congrArg Color.opp turn
    rw [eq] at safe lastMove
    change moveBoard q m _ = _ at hw hb hp
    obtain ⟨k,hd⟩ := lastMove.dst
    have nb : b ≠ m.dst := by
      intro h
      rw [h] at hb
      exact opp_ne c (congrArg Piece.color (Option.some.inj (hb.symm.trans hd)))
    have eb := lastMove.keep hb nb (by simp)
    have pd : p = m.dst := by
      apply Classical.byContradiction
      intro hn
      have old := lastMove.keep hp hn (by simp)
      have bad := no_check safe eb old
      rw [full_check _ hc] at bad
      contradiction
    subst p
    have nw : w ≠ m.dst := by intro h; rw [h,hp] at hw; cases hw
    have ew := lastMove.keep hw nw (by simp)
    cases lastMove with
    | walk _ _ e => rw [e,mv_dst] at hp; cases hp
    | castle _ _ a _ _ => rw [a] at hp; cases hp
    | pawn _ _ _ arr a _ _ =>
      rw [a] at hp
      cases hp
      rcases arr with h | h
      · cases h.1
      exact (hl h.1).elim
    | piece _ ne nk _ hs geo e =>
      rw [e,mv_dst] at hp
      cases hp
      exact List.any_eq_true.mpr ⟨_,mem_allSq _,slide_source ew eb hs nk ne geo⟩

theorem defender {q : Position} (h : Fits l w b) (hr : Reachable q) (turn : q.turn = l.c.opp)
    (hm : Last q.board (board l w b) l.c.opp s d) : defUndo l w b = true := by
  have safe := (reachable_inv hr).safe
  rw [turn] at safe
  cases hm with
  | piece k _ nk _ _ _ e =>
    exact (nk (h.enemy (e.symm ▸ mv_dst ..)).2).elim
  | pawn _ nk _ _ hd _ _ => exact (nk (h.enemy hd).2).elim
  | castle _ _ _ ht _ => cases (h.enemy ht).2
  | walk hs st e =>
    have hd : board l w b d = some ⟨l.c.opp,.king⟩ := by rw [e,mv_dst]
    obtain ⟨rfl,_⟩ := h.enemy hd
    have hw := h.owner
    have hp := extra l w d
    rw [e] at hw hp
    have ew := (mv_old (by rw [hw]; simp : mv q.board s d ⟨l.c.opp,.king⟩ w ≠ none) h.wb).2.symm.trans hw
    obtain ⟨ps,ep⟩ := mv_old (by rw [hp]; simp : mv q.board s d ⟨l.c.opp,.king⟩ l.p ≠ none) h.bp.symm
    have farSW := separate safe (b := w) (by rw [opp_opp]; exact ew) hs
    have farWS : far w s = true := by simp [far] at *; omega
    unfold defUndo
    refine List.any_eq_true.mpr ⟨s,mem_allSq _,?_⟩
    simp only [Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,beq_iff_eq,Bool.not_eq_true']
    refine ⟨⟨⟨st,farWS⟩,ps.symm⟩,?_⟩
    by_cases k : l.k = .bishop
    · by_cases hl : rank l.p = lastRank l.c
      · exact .inl (.inl (.inr hl))
      cases hc : check Low.full l.c .bishop s l.p with
      | false => exact .inl (.inr rfl)
      | true =>
        have old := ep.symm.trans hp
        rw [k] at old
        exact .inr (bishopPrev hr turn ew hs old hl hc)
    exact .inl (.inl (.inl k))

theorem uncovered {a : Piece} (eq : board l w b = mv f s d a)
    (safe : kingSafe f l.c.opp = true) (hb : f b = some ⟨l.c.opp,.king⟩)
    (hp : f p = some ⟨l.c,l.k⟩) :
    check (wall w b l.p s) l.c l.k b p = false := by
  rw [Bool.eq_false_iff]
  intro hc
  apply Bool.noConfusion ((no_check safe hb hp).symm.trans (mono_check _ hc))
  intro i hi
  simp [wall,Low.full] at hi
  have id : i ≠ d := by
    intro e
    have a1 : board l w b i = none := by simp [board,bare,setSq,hi]
    rw [eq,e,mv_dst] at a1
    contradiction
  rw [← mv_ne f a hi.2 id, ← eq]
  simp [board,bare,setSq,hi]

theorem owner (h : Fits l w b) (r : l.right = false) (safe : kingSafe f l.c.opp = true)
    (ranks : BoardInv f) (hm : Last f (board l w b) l.c s d) :
    ownerUndo l w b = true := by
  have hb := h.defender
  obtain ⟨k,hd⟩ := hm.dst
  have bd : b ≠ d := by
    intro e
    rw [← e] at hd
    exact opp_ne l.c (congrArg Piece.color (Option.some.inj (hb.symm.trans hd)))
  have eb := hm.keep hb bd (by simp)
  unfold ownerUndo
  simp only [Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,beq_iff_eq,
    Bool.not_eq_true',List.any_eq_true]
  refine ⟨r,?_⟩
  cases hm with
  | walk hs st e =>
    have a : board l w b d = some ⟨l.c,.king⟩ := by rw [e,mv_dst]
    have dw := ((h.own a).resolve_right fun g => h.nk g.2.symm).1
    subst d
    have hp := extra l w b
    rw [e] at hp
    obtain ⟨ps,ep⟩ := mv_old (by rw [hp]; simp : mv f s w ⟨l.c,.king⟩ l.p ≠ none) h.wp.symm
    exact .inl (.inl (.inl (.inl ⟨_,mem_allSq _,⟨⟨st,separate safe eb hs⟩,ps.symm⟩,
      uncovered e safe eb (ep.symm.trans hp)⟩)))
  | piece k ne nk np hs geo e =>
    have a : board l w b d = some ⟨l.c,k⟩ := by rw [e,mv_dst]
    obtain ⟨rfl,rfl⟩ := (h.own a).resolve_left fun g => nk g.2
    have hw := h.owner
    rw [e] at hw
    have ew := (mv_old (by rw [hw]; simp : mv f s l.p ⟨l.c,l.k⟩ w ≠ none) h.wp).2.symm.trans hw
    exact .inl (.inl (.inl (.inr ⟨np,_,mem_allSq _,slide_source ew eb hs nk ne geo,
      uncovered e safe eb hs⟩)))
  | pawn _ nk hs arr a src _ =>
    obtain ⟨rfl,rfl⟩ := (h.own a).resolve_left fun g => nk g.2
    rcases arr with h1|⟨hl,st⟩
    · exact .inl (.inl (.inr h1))
    have rs := ranks.pawnRanks _ _ hs
    have ne : rank s ≠ rank l.p := by rw [hl]; cases l.c <;> simp [lastRank] <;> omega
    have sw : s ≠ w := by intro e; rw [e,h.owner] at src; contradiction
    have sb : s ≠ b := by intro e; rw [e,h.defender] at src; contradiction
    exact .inl (.inr ⟨hl,s,mem_allSq s,⟨⟨⟨st,ne⟩,sw⟩,sb⟩,Bool.eq_false_iff.mpr (fun h0 => Bool.noConfusion ((no_check safe eb hs).symm.trans (full_check f h0)))⟩)
  | castle t hf _ ht _ =>
    obtain ⟨rfl,hk⟩ := (h.own ht).resolve_left (by simp)
    exact .inr ⟨hk.symm,hf⟩

theorem lost {m : Move} {a : Castling} (nonzero : flags c p ≠ Low.noC)
    (touch : m.dst = home c ∨ m.dst = p) (eq : newCastling a m = flags c p) : False := by
  cases c <;> simp [flags,Low.noC] at nonzero
  · by_cases h : p = 7
    · have e := congrArg Castling.wk eq
      rcases touch with t|t <;> simp [newCastling,flags,h,t,home] at e <;> omega
    · have e := congrArg Castling.wq eq
      have h0 := nonzero h
      rcases touch with t|t <;> simp [newCastling,flags,h0,t,home] at e <;> omega
  · by_cases h : p = 63
    · have e := congrArg Castling.bk eq
      rcases touch with t|t <;> simp [newCastling,flags,h,t,home] at e <;> omega
    · have e := congrArg Castling.bq eq
      have h0 := nonzero h
      rcases touch with t|t <;> simp [newCastling,flags,h0,t,home] at e <;> omega

def Real (l : Layer) (w b : Sq) (t : Bool) : Prop :=
  Fits l w b ∧ (l.right = true → w = home l.c) ∧ Reachable (pos l w b t)

theorem needed {t : Bool} (good : ok l = true) (h : Real l w b t) :
    (if t then ownerUndo l w b else defUndo l w b) = true := by
  have prev : ∃ q m, Reachable q ∧ legal q m = true ∧ apply q m = pos l w b t := by
    have hr := h.2.2
    generalize he : pos l w b t = x at hr
    cases hr with
    | start =>
      have a := h.1.count
      change men (pos l w b t).board = 3 at a
      rw [he,show men initial.board = 32 by decide +kernel] at a
      contradiction
    | step hq leg => exact ⟨_,_,hq,leg,rfl⟩
  obtain ⟨q,m,hq,leg,eq⟩ := prev
  have inv := reachable_inv hq
  have hm := last inv leg
  have e : moveBoard q m = board l w b := congrArg Position.board eq
  rw [e] at hm
  have et : q.turn.opp = (if t then l.c.opp else l.c) := congrArg Position.turn eq
  cases t with
  | false =>
    have turn : q.turn = l.c.opp := by simp only [Bool.false_eq_true,ite_false] at et; rw [← et,opp_opp]
    rw [turn] at hm
    exact defender h.1 hq turn hm
  | true =>
    have turn : q.turn = l.c := by
      simpa only [ite_true,opp_opp] using congrArg Color.opp et
    have safe := inv.safe
    rw [turn] at hm safe
    apply owner h.1 _ safe inv.board hm
    rw [Bool.eq_false_iff]
    intro r
    have cr : newCastling q.castling m = flags l.c l.p := by
      simpa only [apply,pos,r,ite_true] using congrArg Position.castling eq
    simp [ok,r] at good
    obtain ⟨k,hk⟩ := hm.dst
    apply lost good.2.2 _ cr
    rcases h.1.own hk with hk|hk
    · exact .inl (hk.1.trans (h.2.1 r))
    exact .inr hk.1

end Chess.Few.Three
