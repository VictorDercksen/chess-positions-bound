import ChessBound.Few.Four.Layout

/-! The single-right row has one moving king and at most one mobile non-king. -/
namespace Chess.Few.Four.Single

def rook (c : Color) (short : Bool) : Sq :=
  if short then Wings.right c else Wings.left c

def flag (c : Color) (short : Bool) : Castling := Three.flags c (rook c short)

/-- Identify the unique right by colour and wing. -/
theorem identify {r : Castling} (n : rightsCount r = 1) :
    ∃ c s, r = flag c s := by
  have test : ∀ a b d e : Bool, rightsCount ⟨a,b,d,e⟩ = 1 →
      (⟨a,b,d,e⟩ : Castling) = flag .white true ∨
      (⟨a,b,d,e⟩ : Castling) = flag .white false ∨
      (⟨a,b,d,e⟩ : Castling) = flag .black true ∨
      (⟨a,b,d,e⟩ : Castling) = flag .black false := by decide +kernel
  cases r
  rcases test _ _ _ _ n with h|h|h|h <;> exact ⟨_,_,h⟩

variable {u : Position} {c : Color} {s : Bool}

/-- Neither member of the home pair could be the last destination. -/
theorem untouched {p : Position} {m : Move} (h : (apply p m).castling = flag c s) :
    m.dst ≠ Three.home c ∧ m.dst ≠ rook c s := by
  cases c <;> cases s <;>
    simp [apply,newCastling,flag,rook,Three.home,Wings.left,Wings.right,Three.flags] at h ⊢
  · exact ⟨fun e => h.2.1.1.2.2 (congrArg Fin.val e),h.2.1.2.2⟩
  · exact ⟨fun e => h.1.1.2.2 (congrArg Fin.val e),fun e => h.1.2.2 (congrArg Fin.val e)⟩
  · exact ⟨fun e => h.2.2.2.1.2.2 (congrArg Fin.val e),fun e => h.2.2.2.2.2 (congrArg Fin.val e)⟩
  · exact ⟨fun e => h.2.2.1.1.2.2 (congrArg Fin.val e),fun e => h.2.2.1.2.2 (congrArg Fin.val e)⟩

/-- The two held squares contain the matching king and rook. -/
theorem held (hr : Reachable u) (h : u.castling = flag c s) :
    u.board (Three.home c) = some ⟨c,.king⟩ ∧ u.board (rook c s) = some ⟨c,.rook⟩ := by
  have cr := (reachable_inv hr).castling
  cases c <;> cases s
  · exact cr.wq (by rw [h]; rfl)
  · exact cr.wk (by rw [h]; rfl)
  · exact cr.bq (by rw [h]; rfl)
  · exact cr.bk (by rw [h]; rfl)

/-- A last move by the right holder needs a third man of that colour. -/
theorem moved (hu : Reachable u) (e : u.castling = flag c s) (turn : u.turn.opp = c) :
    ∃ z k, z ≠ rook c s ∧ k ≠ Kind.king ∧ u.board z = some ⟨c,k⟩ ∧
      (k = .pawn → rank z ≠ pawnRank c) := by
  have hk := (held hu e).1
  have inv := (reachable_inv hu).board
  cases hu with
  | start => cases c <;> cases s <;> cases e
  | @step v m rv leg =>
    have prev := Three.last (reachable_inv rv) leg
    simp only [apply,opp_opp] at turn
    rw [turn] at prev
    obtain ⟨k,dst⟩ := prev.dst
    refine ⟨m.dst,k,(untouched e).2,?_,dst,?_⟩
    · rintro rfl
      exact (untouched e).1 (Three.onlyKing inv hk dst)
    · rintro rfl
      generalize moveBoard v m = g at prev dst
      cases prev with
      | walk _ _ eq => rw [eq,mv_dst] at dst; cases dst
      | piece _ _ _ np _ _ eq => rw [eq,mv_dst] at dst; cases dst; contradiction
      | pawn _ _ _ arr a _ _ =>
        rw [a] at dst
        cases dst
        rcases arr with ⟨_,ne⟩|⟨rankEq,_⟩
        · exact ne
        · cases c <;> simp [lastRank,pawnRank] at rankEq ⊢ <;> omega
      | castle _ _ a _ _ => rw [a] at dst; cases dst

/-- If the holder just moved, both extra pieces are friendly. -/
theorem sameSide {l : Layout} (f : l.Fits) (hr : Reachable l.pos)
    (h : l.rights = flag c s) (t : l.turn.opp = c) :
    l.a.color = c ∧ l.b.color = c := by
  obtain ⟨z,k,ne,nk,eq,_⟩ := moved hr h t
  have r := (held hr h).2
  have a := Layout.extra eq nk
  have b := Layout.extra r (by change Kind.rook ≠ Kind.king; decide)
  rcases a with a|a <;> rcases b with b|b
  · exact (ne (a.trans b.symm)).elim
  · rw [a,f.left] at eq
    rw [b,Layout.right] at r
    exact ⟨congrArg Piece.color (Option.some.inj eq),congrArg Piece.color (Option.some.inj r)⟩
  · rw [a,Layout.right] at eq
    rw [b,f.left] at r
    exact ⟨congrArg Piece.color (Option.some.inj r),congrArg Piece.color (Option.some.inj eq)⟩
  · exact (ne (a.trans b.symm)).elim

/-- The home king fixes one of the two coordinates of every pair mask. -/
theorem fixed {l : Layout} (f : l.Fits) (hr : Reachable l.pos) (h : l.rights = flag c s) :
    (if l.turn = c then l.x else l.y) = Three.home c := by
  have hk := (held hr h).1
  have inv := (reachable_inv hr).board
  rcases Three.other c l.turn with e|e
  · rw [e,ite_eq_left rfl]
    rw [e] at hk
    exact Three.onlyKing inv hk f.king
  · rw [e,ite_eq_right (opp_ne l.turn).symm]
    rw [e] at hk
    exact Three.onlyKing inv hk f.other

/-- The right holder cannot have left a pawn on its home rank as the extra man. -/
theorem mobile {l : Layout} (hr : Reachable l.pos)
    (h : l.rights = flag c s) (t : l.turn.opp = c) {p : Sq}
    (hp : l.pos.board p = some ⟨c,.pawn⟩) : rank p ≠ pawnRank c := by
  have r := (held hr h).2
  have pr : p ≠ rook c s := by intro e; rw [e,r] at hp; cases hp
  obtain ⟨z,k,ne,nk,eq,rankOK⟩ := moved hr h t
  have a := Layout.extra eq nk
  have b := Layout.extra r (by change Kind.rook ≠ Kind.king; decide)
  have d := Layout.extra hp (by change Kind.pawn ≠ Kind.king; decide)
  have zp : z = p := by grind
  rw [zp,hp] at eq
  cases eq
  exact zp ▸ rankOK rfl

end Chess.Few.Four.Single
