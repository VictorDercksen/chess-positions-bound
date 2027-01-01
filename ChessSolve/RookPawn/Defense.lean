import ChessSolve.RookPawn.Policy

namespace Chess.RookPawn
open Box

structure Zone (w a b : Sq) (c : Color) : Prop where
  pawn : a ∈ pawns
  post : b ∈ posts
  distinct : a ≠ b
  free : w ≠ a
  kings : apart w b = true
  guard : c = .white → b = 57 → a ≠ 48

/-- Closing the set under captures only needs the existing bare-king rule. -/
def Holds (p : Position) : Prop :=
  Bare .white p ∨ ∃ w a b, Zone w a b p.turn ∧ p = pos w a b p.turn

variable {w a b : Sq} {c : Color}

/-- Extract the checked answer for a particular placement. -/
theorem Zone.checked (h : Zone w a b .black) : checkReply w a b = true := by
  have e := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 replies
    b h.post) a h.pawn) w (mem_allSq w)
  simpa [h.distinct, h.free, h.kings] using e

/-- An occupied square other than Black's king cannot contain a black pawn. -/
theorem noEnemyPawn (w a b t : Sq) : board w a b t ≠ some ⟨.black, .pawn⟩ := by
  unfold board
  repeat' split
  all_goals simp

/-- No en passant target is recorded, even for a double push. -/
theorem ep_none (w a b : Sq) (c : Color) (m : Move) :
    newEp (pos w a b c) m = none := by
  suffices h : (board w a b m.src = some ⟨c, .pawn⟩ →
      ∀ t, board w a b t ≠ some ⟨c.opp, .pawn⟩) by
    unfold newEp
    split
    · rename_i he
      simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true, Option.any_eq_true] at he
      obtain ⟨⟨hs, -⟩, _, _, t, _, ht⟩ := he
      exact (h hs t ht).elim
    · rfl
  cases c with
  | white => exact fun _ t => noEnemyPawn w a b t
  | black => exact fun e => (noEnemyPawn w a b _ e).elim

/-- With all rights clear a placement equality determines the new position. -/
theorem after {w' a' b' : Sq} {m : Move}
    (h : moveBoard (pos w a b c) m = board w' a' b') :
    apply (pos w a b c) m = pos w' a' b' c.opp := by
  unfold apply
  rw [h, ep_none]
  rfl

/-- A checked Black king step stays in the zone or takes the last pawn. -/
theorem blackStep (h : Zone w a b .black) {d : Sq} (hd : d ∈ posts)
    (hk : apart w d = true) (hg : ¬ (d = 57 ∧ a = 48)) :
    Holds (apply (pos w a b .black) ⟨b,d,none⟩) := by
  have hb : file b ≠ 4 := by
    have := h.post
    simp [posts] at this
    rcases this with rfl | rfl | rfl <;> decide
  have e : moveBoard (pos w a b .black) ⟨b,d,none⟩ =
      mv (board w a b) b d ⟨.black, .king⟩ :=
    moveBoard_plain (by simp [pos, board]) rfl (by decide) (fun _ e => (hb e).elim)
  by_cases cap : a = d
  · left
    refine ⟨?_, ⟨rfl,rfl⟩, by intro ht; cases ht⟩
    intro s k hs
    change moveBoard _ _ s = _ at hs
    rw [e, ← cap] at hs
    unfold mv setSq board at hs
    repeat' split at hs
    all_goals simp_all
  · have hw : w ≠ b := (bne_iff_ne.mp (Bool.and_eq_true_iff.mp h.kings).1)
    have eq : apply (pos w a b .black) ⟨b,d,none⟩ = pos w a d .white := by
      apply after
      rw [e]
      funext s
      by_cases sb : s = b
      · subst s
        simp [mv, setSq, board, Ne.symm h.distinct, Ne.symm hw]
      · simp [mv, setSq, board, sb]
    rw [eq]
    exact .inr ⟨w,a,d,⟨h.pawn,hd,cap,h.free,hk,fun _ ed ea => hg ⟨ed,ea⟩⟩,rfl⟩

/-- King separation yields both a distinct square and a forbidden step. -/
theorem apart_iff : apart w b = true ↔ w ≠ b ∧ w ∉ kgT b := by
  simp [apart]

/-- A push from a post in the zone cannot promote. Only a8 could
be the destination, and then it would have to be occupied. -/
theorem push (h : Zone w a b .white) {d : Sq} (hd : board w a b d = none)
    (hs : shift a (0, fwd .white) = some d ∨
      rank a = pawnRank .white ∧ shift a (0, 2 * fwd .white) = some d) :
    d ∈ pawns ∧ rank d ≠ lastRank .white ∧ file a = file d := by
  have geom : ∀ x y : Sq, x ∈ pawns →
      (shift x (0, fwd .white) = some y ∨
        rank x = pawnRank .white ∧ shift x (0, 2 * fwd .white) = some y) →
      (y ∈ pawns ∧ rank y ≠ lastRank .white ∧ file x = file y) ∨
      (x = 48 ∧ y = 56) := by decide +kernel
  rcases geom a d h.pawn hs with ok | ⟨rfl,rfl⟩
  · exact ok
  have hb := h.post
  simp [posts] at hb
  rcases hb with rfl | rfl | rfl
  · simp [board] at hd
  · exact (h.distinct rfl).elim
  · exact (h.guard rfl rfl rfl).elim

/-- White has only a king step or a forward pawn push. -/
theorem whiteStep (h : Zone w a b .white) (m : Move)
    (hl : legal (pos w a b .white) m = true) :
    Holds (apply (pos w a b .white) m) := by
  obtain ⟨s,d,k⟩ := m
  obtain ⟨hwb, hfar⟩ := apart_iff.mp h.kings
  have ha : board w a b a = some ⟨.white,.pawn⟩ := by simp [board, h.distinct]
  have hw : board w a b w = some ⟨.white,.king⟩ := by simp [board,hwb,h.free]
  have src : s = a ∨ s = w := by
    obtain ⟨⟨c,q⟩, hq, hc, -⟩ := legal_reach hl
    change c = .white at hc
    subst c
    change board w a b s = _ at hq
    unfold board at hq
    split at hq
    · cases hq
    · split at hq
      · exact .inl (by assumption)
      · split at hq
        · exact .inr (by assumption)
        · cases hq
  have hp := (Bool.and_eq_true_iff.mp hl).1
  have safe := (Bool.and_eq_true_iff.mp hl).2
  rcases src with e | e <;> subst s
  · simp only [pseudoLegal, pos, ha, Bool.and_eq_true, pawnOk, Bool.or_eq_true,
      beq_iff_eq, Option.any_eq_true] at hp
    have empty : board w a b d = none ∧ (shift a (0, fwd .white) = some d ∨
        rank a = pawnRank .white ∧ shift a (0, 2 * fwd .white) = some d) := by
      rcases hp.2.2 with (e | e) | e
      · exact ⟨e.2, .inl e.1⟩
      · exact ⟨e.1.2, .inr e.1.1⟩
      · rcases e.2 with ⟨⟨c,q⟩,he,hc⟩ | e
        · change c = .black at hc
          subst c
          have db : d = b := by
            unfold board at he
            split at he
            · assumption
            · repeat' split at he
              all_goals cases he
          subst d
          have impossible : ∀ x y : Sq, x ∈ pawns → y ∈ posts →
              x ∈ pawnT .white y → y = 57 ∧ x = 48 := by decide +kernel
          have j := impossible a b h.pawn h.post ((mem_pawnT _ _ _).2 (by
            rcases e.1 with e | e
            · exact .inr (shift_symm e)
            · exact .inl (shift_symm e)))
          exact (h.guard rfl j.1 j.2).elim
        · cases e
    obtain ⟨hd,hr,hf⟩ := push h empty.1 empty.2
    have hk : k = none := by simpa [hr] using hp.2.1
    subst k
    have hdb : d ≠ b := by intro e; subst d; simp [board] at empty
    have hwd : w ≠ d := by intro e; subst d; rw [hw] at empty; cases empty.1
    have eq : apply (pos w a b .white) ⟨a,d,none⟩ = pos w d b .black := by
      apply after
      rw [moveBoard_pawn (p := pos w a b .white) (m := ⟨a,d,none⟩) (k := .pawn) (c := .white) ha (.inl ⟨rfl,rfl⟩) (.inl hf)]
      funext t
      by_cases td : t = d
      · subst t; simp [mv, setSq, board, hdb]
      by_cases ta : t = a
      · subst t; simp [mv, setSq, board, td, h.distinct, Ne.symm h.free]
      simp [pos, mv, setSq, board, td, ta]
    rw [eq]
    exact .inr ⟨w,d,b,⟨hd,h.post,hdb,hwd,h.kings,by intro e; cases e⟩,rfl⟩
  · simp only [pseudoLegal, pos, hw, Bool.and_eq_true, isCastle, Castling.kingside,
      Castling.queenside, Bool.and_false, Bool.false_and, Bool.or_false, beq_iff_eq] at hp
    have hm := (mem_kgT w d).2 hp.2.2
    have hdb : d ≠ b := by intro e; subst d; exact hfar (kgT_symm _ _ hm)
    have hda : d ≠ a := by intro e; subst d; simp [ha] at hp
    have hk : k = none := hp.2.1
    subst k
    have eq : moveBoard (pos w a b .white) ⟨w,d,none⟩ = board d a b := by
      rw [moveBoard_plain (p := pos w a b .white) (m := ⟨w,d,none⟩) (c := .white) (k := .king) hw rfl (by decide)
        (fun _ e => ⟨fun f => kgT_file _ _ hm ⟨e,.inl f⟩,fun f => kgT_file _ _ hm ⟨e,.inr f⟩⟩)]
      funext t
      by_cases td : t = d
      · subst t; simp [mv,setSq,board,hdb,hda]
      by_cases tw : t = w
      · subst t; simp [mv,setSq,board,td,hwb,h.free]
      simp [mv,pos,setSq,board,td,tw]
    rw [eq] at safe
    have far : d ∉ kgT b := by
      intro adj
      have e := kingSafe_spec (c := .white) (s := d) safe (by simp [board,hdb,hda])
      have hit := attacked_king (b := board d a b) (c := .black) (kgT_symm _ _ adj)
        (by simp [board])
      exact Bool.noConfusion (e.symm.trans hit)
    rw [after eq]
    exact .inr ⟨d,a,b,⟨h.pawn,h.post,h.distinct,hda,apart_iff.mpr ⟨hdb,far⟩,
      by intro e; cases e⟩,rfl⟩

/-- Black is never mated and can preserve the zone whenever a move exists. -/
theorem defend (h : Zone w a b .black) :
    let p := pos w a b .black
    ¬ Mated p ∧ ((∃ m, legal p m = true) → ∃ m, legal p m = true ∧ Holds (apply p m)) := by
  have e := h.checked
  unfold checkReply at e
  cases r : reply w a b with
  | none =>
    simp only [r,Bool.and_eq_true] at e
    exact ⟨fun hm => Bool.noConfusion (e.1.symm.trans hm.2), fun ⟨m,hl⟩ =>
      (Bool.noConfusion (allLegal_spec e.2 m hl))⟩
  | some d =>
    simp only [r, Bool.and_eq_true, List.contains_iff_mem, Bool.not_eq_true',
      Bool.eq_false_iff] at e
    obtain ⟨⟨⟨hl,hd⟩,hk⟩,hg⟩ := e
    exact ⟨fun hm => Bool.noConfusion (hl.symm.trans (hm.1 _)),
      fun _ => ⟨_,hl,blackStep h hd hk (by simpa using hg)⟩⟩

/-- The zone and bare-White positions form a safe set for Black. -/
theorem safe : SafeSet .black Holds where
  notMated p hp ht := by
    rcases hp with hb | ⟨w,a,b,h,e⟩
    · exact (bare_safe .white).notMated p hb ht
    rw [ht] at h e
    rw [e]
    exact (defend h).1
  own p hp ht he := by
    rcases hp with hb | ⟨w,a,b,h,e⟩
    · obtain ⟨m,hl,h'⟩ := (bare_safe .white).own p hb ht he
      exact ⟨m,hl,.inl h'⟩
    rw [ht] at h e
    rw [e] at he ⊢
    exact (defend h).2 he
  other p hp ht m hl := by
    rcases hp with hb | ⟨w,a,b,h,e⟩
    · exact .inl ((bare_safe .white).other p hb ht m hl)
    rw [ht] at h e
    rw [e] at hl ⊢
    exact whiteStep h m hl

end Chess.RookPawn
