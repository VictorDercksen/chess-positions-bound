import ChessBound.Few.Masks

/-! Necessary conditions on the last move, including checks which could
not have been present before the move. -/
namespace Chess.Few.Three

variable {f g : Board} {a b w p s d : Sq} {c : Color} {k : Kind}

theorem mono_check (h : ∀ i, f i = none → g i = none)
    (e : check f c k b p = true) : check g c k b p = true := by
  cases k <;> first | exact e | exact Low.slide_mono h e

theorem no_check (safe : kingSafe f c.opp = true) (king : f b = some ⟨c.opp,.king⟩)
    (man : f p = some ⟨c,k⟩) : check f c k b p = false := by
  have h := kingSafe_spec safe king
  rw [opp_opp] at h
  rw [← from_eq _ man, Bool.eq_false_iff]
  intro ha
  rw [attacked_iff.mpr ⟨_,ha⟩] at h
  contradiction

theorem separate (safe : kingSafe f c.opp = true) (king : f b = some ⟨c.opp,.king⟩)
    (man : f w = some ⟨c,.king⟩) : far w b = true := by
  have ne : b ≠ w := by
    rintro rfl
    exact opp_ne c (congrArg Piece.color (Option.some.inj (king.symm.trans man)))
  have ns : step b w ≠ true := by
    intro e
    have h := no_check safe king man
    exact Bool.noConfusion (((step_iff b w).mp e).symm.trans h)
  simp [step, far,ne] at ns
  simp [far]
  omega

/-- Pseudo-legality gives a walk, a relocation, a pawn arrival or the two
new occupants after castling. A pawn arrival may have removed another pawn. -/
inductive Last (f g : Board) (c : Color) (s d : Sq) : Prop
  | walk (hs : f s = some ⟨c,.king⟩) (stepOK : step s d = true)
      (eq : g = mv f s d ⟨c,.king⟩)
  | piece (k : Kind) (ne : s ≠ d) (nk : k ≠ .king) (np : k ≠ .pawn) (hs : f s = some ⟨c,k⟩)
      (geo : check f c k s d = true) (eq : g = mv f s d ⟨c,k⟩)
  | pawn (k : Kind) (nk : k ≠ .king) (hs : f s = some ⟨c,.pawn⟩)
      (arr : (k = .pawn ∧ rank d ≠ pawnRank c) ∨
        (rank d = lastRank c ∧ step s d = true))
      (dst : g d = some ⟨c,k⟩) (src : g s = none)
      (keep : ∀ i, i ≠ d → g i ≠ none → g i = f i)
  | castle (t : Sq) (fileOK : file t = 3 ∨ file t = 5)
      (hd : g d = some ⟨c,.king⟩) (ht : g t = some ⟨c,.rook⟩)
      (keep : ∀ i, i ≠ d → i ≠ t → g i ≠ none → g i = f i)

theorem pawn_arrival (hr : 1 ≤ rank s ∧ rank s ≤ 6)
    (hd : (rank d : Int) = rank s + fwd c) (hf : file d ≤ file s + 1 ∧ file s ≤ file d + 1)
    (hk : Arrives c d k) :
    k ≠ .king ∧ ((k = .pawn ∧ rank d ≠ pawnRank c) ∨
      (rank d = lastRank c ∧ step s d = true)) := by
  rcases hk with ⟨rfl,_⟩ | ⟨hp,hl⟩
  · refine ⟨by decide,.inl ⟨rfl,?_⟩⟩
    cases c <;> simp [pawnRank,fwd] at * <;> omega
  · refine ⟨(fun e => by rw [e] at hp; cases hp), .inr ⟨hl,?_⟩⟩
    have ne : s ≠ d := by
      rintro rfl
      cases c <;> simp [fwd] at hd <;> omega
    cases c <;> simp [step,far,ne,fwd] at * <;> omega

theorem last {q : Position} {m : Move} (inv : Inv q) (leg : legal q m = true) :
    Last q.board (moveBoard q m) q.turn m.src m.dst := by
  unfold legal at leg
  rw [Bool.and_eq_true] at leg
  have hp := leg.1
  obtain ⟨sh,hd⟩ := shape inv hp
  have ne := sh.ne hd
  have single : ∀ k, q.board m.src = some ⟨q.turn,.pawn⟩ →
      (rank m.dst : Int) = rank m.src + fwd q.turn →
      file m.dst ≤ file m.src + 1 ∧ file m.src ≤ file m.dst + 1 →
      Arrives q.turn m.dst k →
      moveBoard q m = mv q.board m.src m.dst ⟨q.turn,k⟩ →
      Last q.board (moveBoard q m) q.turn m.src m.dst := by
    intro k hs hr hf hk e
    obtain ⟨nk,arr⟩ := pawn_arrival (inv.board.pawnRanks _ _ hs) hr hf hk
    rw [e]
    exact .pawn k nk hs arr (mv_dst ..) (mv_src _ _ ne) fun _ h h' => (mv_old h' h).2
  cases sh with
  | plain k np hs _ e =>
    simp only [pseudoLegal,hs, Bool.and_eq_true] at hp
    cases k with
    | pawn => contradiction
    | king =>
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hp
      rcases hp.2.2 with hg | hc
      · exact .walk hs ((step_iff ..).mpr (by simpa [List.any_eq_true] using hg)) e
      obtain ⟨r,t,hf,_,_,_,_,_,eq⟩ := castle_move hs hp.2.1 hc
      have h1 : file t = 3 ∨ file t = 5 := hf.elim (fun h => .inr h.2.2) (fun h => .inl h.2.2)
      have h2 : t ≠ m.dst := by rintro rfl; rcases hf with h|h <;> omega
      have h3 : r ≠ m.dst := by rintro rfl; rcases hf with h|h <;> omega
      rw [eq]
      apply Last.castle t h1 (by rw [mv_ne _ _ h3.symm h2.symm, mv_dst]) (mv_dst ..)
      intro i h ht hi
      have a := (mv_old hi ht).2
      rw [a] at hi ⊢
      exact (mv_old hi h).2
    | _ =>
      apply Last.piece _ ne (by decide) np hs _ e
      simp only [Bool.and_eq_true] at hp
      exact hp.2.2
  | push k hs _ h hk e =>
    rw [shift_eq] at h
    simp only at h
    exact single k hs h.2 (by omega) hk e
  | capture k _ hs _ h hk e =>
    apply single k hs _ _ hk e <;>
      rcases h with h|h <;> rw [shift_eq] at h <;> simp only at h <;> omega
  | double _ hs _ _ hr _ h e =>
    rw [shift_eq] at h
    have a : rank m.dst ≠ pawnRank q.turn := by
      rcases fwd_cases q.turn with g|g <;> simp only [g.2] at h hr ⊢ <;> omega
    rw [e]
    exact .pawn .pawn (by decide) hs (.inl ⟨rfl,a⟩) (mv_dst ..) (mv_src _ _ ne)
      fun _ h h' => (mv_old h' h).2
  | enPassant cap hs _ _ h _ e =>
    have a : rank m.dst ≠ pawnRank q.turn := by
      have r := inv.board.pawnRanks _ _ hs
      rcases h with h|h <;> rw [shift_eq] at h <;>
        rcases fwd_cases q.turn with g|g <;> simp only [g.2] at h ⊢ <;> omega
    rw [e]
    exact .pawn .pawn (by decide) hs (.inl ⟨rfl,a⟩) (mv_dst ..) (mv_src _ _ ne)
      fun i h h' => ((delta_ep _ _ _ _ _ _).keep i h').resolve_left h
  | castle r t hs _ _ ht _ _ _ _ _ hrd htd e =>
    simp only [pseudoLegal, hs, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hp
    rcases hp.2.2 with hg | hc
    · obtain ⟨d,hd,h⟩ := List.any_eq_true.mp hg
      have e2 := moveBoard_plain hs hp.2.1 (by decide) (by
        intro _ hf
        have := kingDirs_small d hd
        rw [beq_iff_eq,shift_eq] at h
        omega)
      have a : moveBoard q m t = some ⟨q.turn,.rook⟩ := by rw [e,mv_dst]
      have hn : t ≠ m.src := by rintro rfl; rw [ht] at hs; cases hs
      rw [e2,mv_ne _ _ hn htd,ht] at a
      cases a
    obtain ⟨r,t,hf,_,_,_,_,_,eq⟩ := castle_move hs hp.2.1 hc
    have h1 : file t = 3 ∨ file t = 5 := hf.elim (fun h => .inr h.2.2) (fun h => .inl h.2.2)
    have h2 : t ≠ m.dst := by rintro rfl; rcases hf with h|h <;> omega
    have h3 : r ≠ m.dst := by rintro rfl; rcases hf with h|h <;> omega
    rw [eq]
    apply Last.castle t h1 (by rw [mv_ne _ _ h3.symm h2.symm, mv_dst]) (mv_dst ..)
    intro i h ht hi
    have a := (mv_old hi ht).2
    rw [a] at hi ⊢
    exact (mv_old hi h).2

end Chess.Few.Three
