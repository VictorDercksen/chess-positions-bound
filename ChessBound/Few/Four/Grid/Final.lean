import ChessBound.Few.Last

/-! The last move with its full geometry. Compared with `Three.Last` this keeps the
source of a pawn arrival, the captured pawn of an en passant capture with the double
step before it, and the squares and the safe crossing of a castling move. -/
namespace Chess.Few.Four.Grid
open Chess.Few.Three

def homeK : Color → Sq
  | .white => 4
  | .black => 60

/-- King destination, rook destination and rook source. -/
def castles : Color → List (Sq × Sq × Sq)
  | .white => [(6,5,7),(2,3,0)]
  | .black => [(62,61,63),(58,59,56)]

inductive Final (q : Position) (g : Board) (c : Color) (s d : Sq) : Prop
  | walk (hs : q.board s = some ⟨c,.king⟩) (st : step s d = true) (eq : g = mv q.board s d ⟨c,.king⟩)
  | piece (k : Kind) (ne : s ≠ d) (nk : k ≠ .king) (np : k ≠ .pawn) (hs : q.board s = some ⟨c,k⟩)
      (geo : check q.board c k s d = true) (eq : g = mv q.board s d ⟨c,k⟩)
  | push (k : Kind) (hs : q.board s = some ⟨c,.pawn⟩) (hd : q.board d = none)
      (h : shift s (0,fwd c) = some d) (arr : Arrives c d k) (eq : g = mv q.board s d ⟨c,k⟩)
  | double (mid : Sq) (hs : q.board s = some ⟨c,.pawn⟩) (hd : q.board d = none)
      (hm : q.board mid = none) (hr : rank s = pawnRank c) (h1 : shift s (0,fwd c) = some mid)
      (h2 : shift s (0,2*fwd c) = some d) (eq : g = mv q.board s d ⟨c,.pawn⟩)
  | capture (k k' : Kind) (hs : q.board s = some ⟨c,.pawn⟩) (hd : q.board d = some ⟨c.opp,k'⟩)
      (h : shift s (1,fwd c) = some d ∨ shift s (-1,fwd c) = some d)
      (arr : Arrives c d k) (eq : g = mv q.board s d ⟨c,k⟩)
  | passant (cap home : Sq) (h1 : shift home (0,fwd c.opp) = some d)
      (h2 : shift home (0,2*fwd c.opp) = some cap) (hs : q.board s = some ⟨c,.pawn⟩) (hd : q.board d = none)
      (hc : q.board cap = some ⟨c.opp,.pawn⟩)
      (h : shift s (1,fwd c) = some d ∨ shift s (-1,fwd c) = some d)
      (ep : q.ep = some d) (nl : rank d ≠ lastRank c)
      (eq : g = mv (setSq q.board cap none) s d ⟨c,.pawn⟩)
  | castle (t h : Sq) (mem : (d,t,h) ∈ castles c) (src : s = homeK c)
      (hs : q.board s = some ⟨c,.king⟩) (hd : q.board d = none) (ht : q.board t = none)
      (hh : q.board h = some ⟨c,.rook⟩) (safe : attacked q.board c.opp t = false)
      (eq : g = mv (mv q.board s d ⟨c,.king⟩) h t ⟨c,.rook⟩)

theorem castle_final {q : Position} {m : Move} (inv : Inv q)
    (hs : q.board m.src = some ⟨q.turn,.king⟩) (hp : m.promo = none) (h : isCastle q m = true) :
    Final q (moveBoard q m) q.turn m.src m.dst := by
  obtain ⟨bd,turn,cr,ep⟩ := q
  obtain ⟨s,d,pr⟩ := m
  simp only at hs hp
  subst hp
  have sq (x y : Sq) (a : file x = file y) (b : rank x = rank y) : x = y := sq_ext a b
  simp only [isCastle,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := h
  cases turn with
  | white =>
    have es : s = 4 := sq _ _ h2 h1
    subst es
    rcases h4 with ⟨⟨⟨⟨⟨a,b⟩,c⟩,d'⟩,_⟩,sf⟩|⟨⟨⟨⟨⟨⟨a,b⟩,_⟩,c⟩,d'⟩,_⟩,sf⟩
    · have ed : d = 6 := sq _ _ a h3
      subst ed
      have e5 : mkSq ((5 : Nat) : Int) ((homeRank .white : Nat) : Int) = some 5 := by decide
      have e6 : mkSq ((6 : Nat) : Int) ((homeRank .white : Nat) : Int) = some 6 := by decide
      simp only [isEmptyAt,safeAt,e5,e6,Option.any_some,beq_iff_eq,Bool.not_eq_true'] at c d' sf
      exact .castle 5 7 (by simp [castles]) rfl hs d' c (inv.castling.wk b).2 sf (by
        simp [moveBoard,hs,mv,show mkSq 7 0 = some 7 by decide,show mkSq 5 0 = some 5 by decide,
          show file (4 : Sq) = 4 by decide,show file (6 : Sq) = 6 by decide,show rank (4 : Sq) = 0 by decide])
    · have ed : d = 2 := sq _ _ a h3
      subst ed
      have e5 : mkSq ((2 : Nat) : Int) ((homeRank .white : Nat) : Int) = some 2 := by decide
      have e6 : mkSq ((3 : Nat) : Int) ((homeRank .white : Nat) : Int) = some 3 := by decide
      simp only [isEmptyAt,safeAt,e5,e6,Option.any_some,beq_iff_eq,Bool.not_eq_true'] at c d' sf
      exact .castle 3 0 (by simp [castles]) rfl hs c d' (inv.castling.wq b).2 sf (by
        simp [moveBoard,hs,mv,show mkSq 0 0 = some 0 by decide,show mkSq 3 0 = some 3 by decide,
          show file (4 : Sq) = 4 by decide,show file (2 : Sq) = 2 by decide,show rank (4 : Sq) = 0 by decide])
  | black =>
    have es : s = 60 := sq _ _ h2 h1
    subst es
    rcases h4 with ⟨⟨⟨⟨⟨a,b⟩,c⟩,d'⟩,_⟩,sf⟩|⟨⟨⟨⟨⟨⟨a,b⟩,_⟩,c⟩,d'⟩,_⟩,sf⟩
    · have ed : d = 62 := sq _ _ a h3
      subst ed
      have e5 : mkSq ((5 : Nat) : Int) ((homeRank .black : Nat) : Int) = some 61 := by decide
      have e6 : mkSq ((6 : Nat) : Int) ((homeRank .black : Nat) : Int) = some 62 := by decide
      simp only [isEmptyAt,safeAt,e5,e6,Option.any_some,beq_iff_eq,Bool.not_eq_true'] at c d' sf
      exact .castle 61 63 (by simp [castles]) rfl hs d' c (inv.castling.bk b).2 sf (by
        simp [moveBoard,hs,mv,show mkSq 7 7 = some 63 by decide,show mkSq 5 7 = some 61 by decide,
          show file (60 : Sq) = 4 by decide,show file (62 : Sq) = 6 by decide,show rank (60 : Sq) = 7 by decide])
    · have ed : d = 58 := sq _ _ a h3
      subst ed
      have e5 : mkSq ((2 : Nat) : Int) ((homeRank .black : Nat) : Int) = some 58 := by decide
      have e6 : mkSq ((3 : Nat) : Int) ((homeRank .black : Nat) : Int) = some 59 := by decide
      simp only [isEmptyAt,safeAt,e5,e6,Option.any_some,beq_iff_eq,Bool.not_eq_true'] at c d' sf
      exact .castle 59 56 (by simp [castles]) rfl hs c d' (inv.castling.bq b).2 sf (by
        simp [moveBoard,hs,mv,show mkSq 0 7 = some 56 by decide,show mkSq 3 7 = some 59 by decide,
          show file (60 : Sq) = 4 by decide,show file (58 : Sq) = 2 by decide,show rank (60 : Sq) = 7 by decide])

/-- The captured pawn stands where the double step ended. -/
theorem taken {q : Position} {m : Move} {cap home land : Sq} (hs : q.board m.src = some ⟨q.turn,.pawn⟩)
    (hd : q.board m.dst = none)
    (h : shift m.src (1,fwd q.turn) = some m.dst ∨ shift m.src (-1,fwd q.turn) = some m.dst)
    (nl : rank m.dst ≠ lastRank q.turn) (pr : m.promo = none)
    (a2 : shift home (0,fwd q.turn.opp) = some m.dst) (a3 : shift home (0,2*fwd q.turn.opp) = some land)
    (a5 : q.board land = some ⟨q.turn.opp,.pawn⟩)
    (eq : moveBoard q m = mv (setSq q.board cap none) m.src m.dst ⟨q.turn,.pawn⟩) : cap = land := by
  have hf : file m.src ≠ file m.dst := by
    rcases h with h1 | h1 <;> rw [shift_eq] at h1 <;> simp only at h1 <;> omega
  have hv : (rank m.dst : Int) = rank m.src + fwd q.turn := by
    rcases h with h1 | h1 <;> rw [shift_eq] at h1 <;> simp only at h1 <;> omega
  have hland : file land = file m.dst ∧ rank land = rank m.src := by
    rw [shift_eq] at a2 a3
    cases ht : q.turn <;> rw [ht] at a2 a3 hv <;> simp only [Color.opp, fwd] at * <;> omega
  have hmk : mkSq (file m.dst) (rank m.src) = some land := by rw [mkSq_eq]; omega
  have e : moveBoard q m land = none := by
    unfold moveBoard
    simp [hs, pr, hf, hd, hmk, setSq]
  apply Classical.byContradiction
  intro ne
  have n1 : land ≠ m.src := by rintro rfl; exact hf hland.1
  have n2 : land ≠ m.dst := by intro e; rw [e,hd] at a5; cases a5
  rw [eq,mv_ne _ _ n1 n2,setSq_ne _ _ (Ne.symm ne),a5] at e
  cases e

theorem final {q : Position} {m : Move} (inv : Inv q) (leg : legal q m = true) :
    Final q (moveBoard q m) q.turn m.src m.dst ∧
      ∀ k, q.board m.dst ≠ some ⟨q.turn,k⟩ := by
  unfold legal at leg
  rw [Bool.and_eq_true] at leg
  have hp := leg.1
  obtain ⟨sh,hd⟩ := shape inv hp
  have ne := sh.ne hd
  refine ⟨?_,hd⟩
  have king (hs : q.board m.src = some ⟨q.turn,.king⟩) : Final q (moveBoard q m) q.turn m.src m.dst := by
    simp only [pseudoLegal,hs,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at hp
    rcases hp.2.2 with hg|hc
    · have st := (step_iff ..).mpr (by simpa [List.any_eq_true] using hg)
      exact .walk hs st (moveBoard_plain hs hp.2.1 (by decide) (by
        intro _ _; simp [step,far] at st; omega))
    · exact castle_final inv hs hp.2.1 hc
  cases sh with
  | plain k np hs _ e =>
    by_cases nk : k = .king
    · subst nk; exact king hs
    · refine .piece k ne nk np hs ?_ e
      simp only [pseudoLegal,hs,Bool.and_eq_true] at hp
      cases k <;> first | contradiction | (simp only [Bool.and_eq_true] at hp; exact hp.2.2)
  | push k hs h0 h hk e => exact .push k hs h0 h hk e
  | double mid hs h0 hm hr h1 h2 e => exact .double mid hs h0 hm hr h1 h2 e
  | capture k k' hs h0 h hk e => exact .capture k k' hs h0 h hk e
  | enPassant cap hs h0 hc h hr e =>
    have ep : q.ep = some m.dst ∧ m.promo = none := ?_
    · obtain ⟨-,home,land,side,-,a2,a3,-,a5,-,-⟩ := inv.ep _ ep.1
      have := taken hs h0 h hr ep.2 a2 a3 a5 e
      subst this
      exact .passant cap home a2 a3 hs h0 hc h ep.1 hr e
    refine ⟨?_,?_⟩
    rotate_left
    · simp only [pseudoLegal,hs,pawnOk,Bool.and_eq_true] at hp
      have := hp.2.1
      rw [beq_eq_false_iff_ne.mpr hr] at this
      simpa using this
    simp only [pseudoLegal,hs,pawnOk,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at hp
    rcases hp.2.2 with (⟨a,_⟩|⟨⟨⟨_,a⟩,_⟩,_⟩)|⟨_,a⟩
    · rcases h with h|h <;> rw [shift_eq] at h a <;> simp only at h a <;> omega
    · rcases h with h|h <;> rw [shift_eq] at h a <;> simp only at h a <;> omega
    · rcases a with a|a
      · rw [h0] at a; cases a
      · exact a
  | castle r t hs _ _ _ _ _ _ _ _ _ _ _ => exact king hs

end Chess.Few.Four.Grid
