import ChessBound.HomePawns.Indexed

/-! An obstruction to a last move. Only one enemy knight can have
arrived on a checking square, and it must have come from a safe origin. -/
namespace Chess.HomePawns

def both (p : Position) : Bool :=
  match p.turn with
  | .white => p.board 21 == some ⟨.black,.knight⟩ && p.board 19 == some ⟨.black,.knight⟩
  | .black => p.board 45 == some ⟨.white,.knight⟩ && p.board 43 == some ⟨.white,.knight⟩

def approach (c : Color) (s : Sq) : Bool :=
  match c with
  | .white => s == 21 || s == 19
  | .black => s == 45 || s == 43

theorem blind {b : Board} {c : Color} (h : danger b c = false)
    {s : Sq} (hs : b s = some ⟨c.opp,.knight⟩) : approach c s = false := by
  apply Bool.eq_false_iff.mpr
  intro e
  cases c <;> simp only [approach, Bool.or_eq_true, beq_iff_eq] at e <;>
    rcases e with rfl|rfl <;> simp [danger, hs, Color.opp] at h

theorem previously_safe {p : Position} (hp : Reachable p) (h : Dense p) :
    danger p.board p.turn.opp = false :=
  ((layout hp h).safe _).mp (reachable_inv hp).safe

/-- If a knight gives check after a quiet move it must be the mover. -/
theorem just_arrived {p : Position} {m : Move} (hp : Reachable p) (hd : Dense p)
    (q : Quiet p m) (s : Sq) (atSq : moveBoard p m s = some ⟨p.turn,.knight⟩)
    (check : approach p.turn.opp s) : s = m.dst := by
  obtain ⟨k, _, board, _⟩ := q.move
  by_cases d : s = m.dst
  · exact d
  rw [board] at atSq
  by_cases a : s = m.src
  · subst s; rw [mv_src _ _ d] at atSq; contradiction
  rw [mv_ne _ _ a d] at atSq
  have safe := blind (previously_safe hp hd) (s := s) (by rwa [opp_opp])
  rw [check] at safe; contradiction

/-- Two knights cannot simultaneously attack the side to move. -/
theorem no_double {p : Position} (hp : Reachable p) (h : Dense p) : both p = false := by
  cases hp with
  | start => rfl
  | @step p m hp hl =>
    obtain ⟨pre,q,_⟩ := classify hp hl h
    apply Bool.eq_false_iff.mpr
    intro yes
    have dest := just_arrived hp pre q
    cases e : p.turn <;> simp only [both, apply, e, Color.opp, Bool.and_eq_true, beq_iff_eq] at yes
    · rw [e] at dest
      have eq := (dest 45 yes.1 rfl).trans (dest 43 yes.2 rfl).symm
      contradiction
    · rw [e] at dest
      have eq := (dest 21 yes.1 rfl).trans (dest 19 yes.2 rfl).symm
      contradiction


/-- A necessary retrograde test. A knight cannot have come from a
square attacking the waiting king. A moved rook has forfeited its right. -/
def retreat (p : Position) : Bool :=
  allSq.any fun t =>
    if p.board t == some ⟨p.turn.opp,.knight⟩ then
      knightDirs.any fun d => (shift t d).any fun s => !approach p.turn s && p.board s == none
    else if p.board t == some ⟨p.turn.opp,.rook⟩ then
      !right p.castling (wing t) && allSq.any fun s => paired s t && p.board s == none
    else false

theorem lost {p : Position} {m : Move} (src : slot p.turn m.src)
    (pair : paired m.src m.dst) :
    right (newCastling p.castling m) (wing m.dst) = false := by
  have test : ∀ c : Color, ∀ a b : Sq, slot c a → paired a b →
      a = corner (wing b) ∨ b = corner (wing b) := by
    intro c; cases c <;> decide +kernel
  have gone (i : Wing) (hit : m.src = corner i ∨ m.dst = corner i) :
      right (newCastling p.castling m) i = false := by
    have all : ∀ j : Wing, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
    rcases all i with rfl|rfl|rfl|rfl <;> rcases hit with eq|eq <;>
      simp +decide [right, newCastling, eq, corner]
  exact gone _ (test _ _ _ src pair)

theorem can_retreat {p : Position} (hp : Reachable p) (h : Dense p) : retreat p = true := by
  cases hp with
  | start => decide +kernel
  | @step p m hp hl =>
    obtain ⟨pre,q,_⟩ := classify hp hl h
    obtain ⟨k, hs, board, kind⟩ := q.move
    have ne : m.src ≠ m.dst := by intro e; rw [e,q.empty] at hs; contradiction
    have vac : moveBoard p m m.src = none := by rw [board, mv_src _ _ ne]
    have endAt : moveBoard p m m.dst = some ⟨p.turn,k⟩ := by rw [board, mv_dst]
    apply List.any_eq_true.mpr
    refine ⟨m.dst, mem_allSq _, ?_⟩
    rcases kind with ⟨rfl, jump⟩ | ⟨rfl, src, _, pair⟩
    · have ok := blind (previously_safe hp pre) (s := m.src) (by rwa [opp_opp])
      simp only [apply, endAt, opp_opp, beq_self_eq_true, ↓reduceIte]
      apply List.any_eq_true.mpr
      obtain ⟨d, hd, hit⟩ := List.any_eq_true.mp jump
      have rev := shift_symm (beq_iff_eq.mp hit)
      exact ⟨_, neg_mem_knight d hd, by simp [rev, ok, vac]⟩
    · have gone := lost (p := p) (m := m) src pair
      simp [apply, endAt, opp_opp, gone]
      exact ⟨m.src, mem_allSq _, pair, vac⟩

end Chess.HomePawns
