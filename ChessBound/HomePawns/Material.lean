import ChessBound.HomePawns.Graph

/-! Exactly two interchangeable knights of each colour and one rook in
each wing. No historical labels on the pieces are needed. -/
namespace Chess.HomePawns

abbrev Wing := Fin 4
def corner : Wing → Sq | 0 => 0 | 1 => 7 | 2 => 56 | _ => 63
def inner : Wing → Sq | 0 => 1 | 1 => 6 | 2 => 57 | _ => 62
def owner (i : Wing) : Color := if i.val < 2 then .white else .black
def rook (i : Wing) : Piece := ⟨owner i, .rook⟩
def wing (x : Sq) : Wing :=
  if rank x = 0 then (if file x < 4 then 0 else 1)
  else (if file x < 4 then 2 else 3)

/-- Any tally invariant under a legal knight jump and a rook toggle is conserved. -/
private theorem preserve (P : Sq → Option Piece → Bool) (empty : ∀ s, P s none = false)
    (knight : ∀ c s t, P s (some ⟨c,.knight⟩) = P t (some ⟨c,.knight⟩))
    (toggle : ∀ c s t, paired s t → P s (some ⟨c,.rook⟩) = P t (some ⟨c,.rook⟩))
    {p : Position} (hp : Reachable p) (h : Dense p) : cntP P p.board = cntP P initial.board := by
  induction hp with
  | start => rfl
  | @step p m hp hl ih =>
    obtain ⟨pre, q, _⟩ := classify hp hl h
    obtain ⟨k, hs, board, kind⟩ := q.move
    have ne : m.src ≠ m.dst := by intro eq; rw [eq, q.empty] at hs; contradiction
    have eq := cntP_mv P empty p.board ⟨p.turn,k⟩ ne
    have same : P m.src (some ⟨p.turn,k⟩) = P m.dst (some ⟨p.turn,k⟩) := by
      rcases kind with ⟨rfl, _⟩ | ⟨rfl, _, _, pair⟩
      · exact knight _ _ _
      · exact toggle _ _ _ pair
    rw [hs, q.empty, empty, same, Bool.toNat_false, Nat.add_zero, ← board] at eq
    exact (Nat.add_right_cancel eq).trans (ih pre)

def horses (b : Board) (c : Color) : List Sq :=
  allSq.filter fun x => b x == some ⟨c,.knight⟩

theorem mem_horses {b : Board} {c : Color} {x : Sq} :
    x ∈ horses b c ↔ b x = some ⟨c,.knight⟩ := by
  simp [horses, mem_allSq]

theorem two_knights {p : Position} (hp : Reachable p) (h : Dense p) (c : Color) :
    (horses p.board c).length = 2 := by
  have eq := preserve (isP c .knight) (fun _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ _ _ => rfl) hp h
  unfold horses
  rw [← List.countP_eq_length_filter]
  exact eq.trans (by cases c <;> decide +kernel)

def onWing (i : Wing) (s : Sq) (a : Option Piece) : Bool :=
  (s == corner i || s == inner i) && a == some (rook i)

theorem one_rook {p : Position} (hp : Reachable p) (h : Dense p) (i : Wing) :
    cntP (onWing i) p.board = 1 := by
  have toggled : ∀ j : Wing, ∀ x y : Sq, paired x y →
      (x == corner j || x == inner j) = (y == corner j || y == inner j) := by
    decide +kernel
  have eq := preserve (onWing i) (by simp [onWing]) (by simp [onWing, rook])
    (by intro c s t a; simp only [onWing, toggled i s t a]) hp h
  have init : ∀ j, cntP (onWing j) initial.board = 1 := by decide +kernel
  exact eq.trans (init i)

def rookSquare (b : Board) (i : Wing) : Sq :=
  if b (corner i) = some (rook i) then corner i else inner i

theorem rook_square {p : Position} (hp : Reachable p) (h : Dense p) (i : Wing) (s : Sq) :
    onWing i s (p.board s) = true ↔ s = rookSquare p.board i := by
  have one := one_rook hp h i
  unfold cntP cnt at one
  rw [List.countP_eq_length_filter, List.length_eq_one_iff] at one
  obtain ⟨x, e⟩ := one
  have spec (t : Sq) : onWing i t (p.board t) = true ↔ t = x := by
    have := List.mem_filter (x := t) (p := fun y => onWing i y (p.board y)) (as := allSq)
    simpa only [e, List.mem_singleton, mem_allSq, true_and] using this.symm
  have atX := (spec x).mpr rfl
  simp only [onWing, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at atX
  rw [spec, rookSquare]
  split
  · rename_i eq
    rw [(spec _).mp (by simp [onWing, eq] : onWing i (corner i) (p.board (corner i)) = true)]
  · rename_i ne
    rw [← atX.1.resolve_left (by intro hx; rw [hx] at atX; exact ne atX.2)]

end Chess.HomePawns
