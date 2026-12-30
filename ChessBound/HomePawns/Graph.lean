import ChessBound.HomePawns.Basic

/-! Exact move graph inside the home-pawn class. -/
namespace Chess.HomePawns

def throne : Color → Sq | .white => 4 | .black => 60

/-- Only two vacant knight approaches to either king survive the wall. -/
def danger (b : Board) : Color → Bool
  | .white => b 21 == some ⟨.black,.knight⟩ || b 19 == some ⟨.black,.knight⟩
  | .black => b 45 == some ⟨.white,.knight⟩ || b 43 == some ⟨.white,.knight⟩

theorem Layout.king {b : Board} (h : Layout b) (c : Color) (s : Sq) :
    b s = some ⟨c,.king⟩ ↔ s = throne c := by
  have test : ∀ a : Color, ∀ x : Sq, wall x = some ⟨a,.king⟩ ↔ x = throne a := by
    intro a; cases a <;> decide +kernel
  constructor
  · intro e
    cases hw : wall s with
    | none => have := h.free _ _ hw e; contradiction
    | some q =>
      apply (test c s).mp
      exact hw.trans ((h.fixed _ _ hw).symm.trans e)
  · exact fun eq => h.fixed _ _ ((test c s).mpr eq)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Layout.attack {b : Board} (h : Layout b) (c : Color) :
    attacked b c.opp (throne c) = danger b c := by

  let fill : Board := fun x => match wall x with
    | some a => some a
    | none => b x
  have eq : b = fill := by
    funext x
    unfold fill
    cases w : wall x with
    | none => rfl
    | some a => exact h.fixed _ _ w
  rw [eq]
  cases c with
  | white =>
    change (((((b 21 == some ⟨.black,.knight⟩ || (b 19 == some ⟨.black,.knight⟩ || false))
      || false) || false) || false) || false) = _
    simp only [Bool.or_false]
    rfl
  | black =>
    change (((((b 45 == some ⟨.white,.knight⟩ || (b 43 == some ⟨.white,.knight⟩ || false))
      || false) || false) || false) || false) = _
    simp only [Bool.or_false]
    rfl

/-- On a board with the fixed wall, safety tests just two squares. -/
theorem Layout.safe {b : Board} (h : Layout b) (c : Color) :
    kingSafe b c = true ↔ danger b c = false := by
  rw [← h.attack]
  constructor
  · intro ok
    exact kingSafe_spec ok ((h.king _ _).mpr rfl)
  · intro ok
    apply List.all_eq_true.mpr
    intro s _
    by_cases e : b s = some ⟨c,.king⟩
    · rw [(h.king _ _).mp e, ok]; simp
    · simp [e]

private theorem adjacent {s t : Sq} (hp : paired s t) (b : Board) :
    slideOk b rookDirs s t := by
  have test : ∀ x y : Sq, paired x y = true →
      rookDirs.any (fun d => (ray x d).head? == some y) = true := by decide +kernel
  obtain ⟨d, mem, head⟩ := List.any_eq_true.mp (test s t hp)
  apply List.any_eq_true.mpr
  refine ⟨d, mem, ?_⟩
  cases e : ray s d with
  | nil => simp [e] at head
  | cons a l =>
    have eq : a = t := by simpa [e] using head
    simp [eq]

/-- A quiet move cannot change the set of checking enemy knights. -/
theorem Quiet.stable {p : Position} {m : Move} (q : Quiet p m) :
    danger (moveBoard p m) p.turn = danger p.board p.turn := by
  obtain ⟨k, hs, e, _⟩ := q.move
  rw [e]
  have keep (s : Sq) :
      (mv p.board m.src m.dst ⟨p.turn,k⟩ s == some ⟨p.turn.opp,.knight⟩) =
      (p.board s == some ⟨p.turn.opp,.knight⟩) := by
    have ne : p.turn ≠ p.turn.opp := by cases p.turn <;> decide
    by_cases hd : s = m.dst
    · simp [hd, mv_dst, q.empty, ne]
    by_cases he : s = m.src
    · subst s; simp [mv_src _ _ hd, hs, ne]
    rw [mv_ne _ _ he hd]
  cases h : p.turn with
  | white => rw [h] at keep; unfold danger; simp only [Color.opp] at keep; simp only [keep]
  | black => rw [h] at keep; unfold danger; simp only [Color.opp] at keep; simp only [keep]

def route (p : Position) (m : Move) : Bool :=
  m.promo == none && p.board m.dst == none &&
    ((p.board m.src == some ⟨p.turn,.knight⟩ && travel .knight m.src m.dst) ||
     (p.board m.src == some ⟨p.turn,.rook⟩ && slot p.turn m.src &&
       slot p.turn m.dst && paired m.src m.dst))

def edge (p : Position) (m : Move) : Bool := route p m && !danger p.board p.turn

theorem Quiet.route_ok {p : Position} {m : Move} (q : Quiet p m) : route p m := by
  obtain ⟨k, hs, _, ⟨rfl, jump⟩ | ⟨rfl, a, b, pair⟩⟩ := q.move
  · simp [route, q.promo, q.empty, hs, travel, jump]
  · simp [route, q.promo, q.empty, hs, a, b, pair]

theorem route_spec {p : Position} {m : Move} (h : route p m) :
    pseudoLegal p m = true ∧ Quiet p m := by
  simp only [route, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨⟨pr, em⟩, ⟨hs, jump⟩ | ⟨⟨⟨hs, a⟩, b⟩, pair⟩⟩ := h
  · change (knightDirs.any fun d => shift m.src d == some m.dst) = true at jump
    exact ⟨by simp [pseudoLegal, hs, em, pr, jump], em, pr, .knight, hs,
      moveBoard_plain hs pr (by decide) nofun, .inl ⟨rfl, jump⟩⟩
  · exact ⟨by simp [pseudoLegal, hs, em, pr, adjacent pair p.board], em, pr,
      .rook, hs, moveBoard_plain hs pr (by decide) nofun, .inr ⟨rfl,a,b,pair⟩⟩

/-- Every route preserves the wall, even before testing king safety. -/
theorem Quiet.preserve {p : Position} {m : Move} (q : Quiet p m) (hb : Layout p.board) :
    Layout (moveBoard p m) := by
  obtain ⟨k, hs, board, kind⟩ := q.move
  have src : wall m.src = none := by
    have test : ∀ x : Sq, (wall x).all (fun a =>
        a.kind != .knight && a.kind != .rook) = true := by decide +kernel
    cases w : wall m.src with
    | none => rfl
    | some a =>
      have bad := test m.src
      have eq := (hb.fixed _ _ w).symm.trans hs
      rw [w, eq] at bad
      rcases kind with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> contradiction
  have dst := hb.vacant q.empty
  rw [board]
  constructor
  · intro s a fixed
    have ns : s ≠ m.src := by intro e; rw [e, src] at fixed; contradiction
    have nd : s ≠ m.dst := by intro e; rw [e, dst] at fixed; contradiction
    rw [mv_ne _ _ ns nd]
    exact hb.fixed s a fixed
  · intro s a free atS
    by_cases dd : s = m.dst
    · subst s
      rw [mv_dst] at atS
      cases atS
      rcases kind with ⟨rfl, _⟩ | ⟨rfl, _, ok, _⟩
      · rfl
      · simp [mobile, ok]
    by_cases ss : s = m.src
    · subst s; rw [mv_src _ _ dd] at atS; contradiction
    rw [mv_ne _ _ ss dd] at atS
    exact hb.free s a free atS

theorem Layout.home {b : Board} (h : Layout b) : Home b := by
  intro c s hs
  apply h.fixed
  cases c <;> simp [wall, initialBoard, pawnRank] at hs ⊢ <;> simp [hs]

/-- Every accepted edge is a legal move in the original game and stays dense. -/
theorem sound {p : Position} {m : Move} (hb : Layout p.board) (hd : Dense p)
    (he : edge p m) : legal p m = true ∧ Dense (apply p m) := by
  simp only [edge, Bool.and_eq_true, Bool.not_eq_true'] at he
  obtain ⟨pseudo, q⟩ := route_spec he.1
  have next := q.preserve hb
  have safe := (next.safe p.turn).mpr (q.stable.trans he.2)
  refine ⟨by simp [legal, pseudo, safe], ?_, next.home⟩
  obtain ⟨k, hs, board, _⟩ := q.move
  have ne : m.src ≠ m.dst := by intro e; rw [e, q.empty] at hs; contradiction
  have pop := mv_men (q := ⟨p.turn,k⟩) (show (p.board m.src).isSome by rw [hs]; rfl) ne
  rw [← board, hd.1, q.empty] at pop
  exact pop

/-- For a reachable dense parent, the reduced test gives exactly its in-class moves. -/
theorem edge_iff {p : Position} (hp : Reachable p) (hd : Dense p) (m : Move) :
    edge p m = true ↔ legal p m = true ∧ Dense (apply p m) := by
  refine ⟨sound (layout hp hd) hd, ?_⟩
  rintro ⟨hl, ha⟩
  have q := (classify hp hl ha).2.1
  have safe : kingSafe (moveBoard p m) p.turn = true := by
    simp only [legal, Bool.and_eq_true] at hl; exact hl.2
  have ok := ((q.preserve (layout hp hd)).safe p.turn).mp safe
  rw [q.stable] at ok
  simp [edge, q.route_ok, ok]

/-- Being checked leaves no in-class reply. -/
theorem no_reply {p : Position} (hp : Reachable p) (hd : Dense p)
    (check : danger p.board p.turn) (m : Move) (hl : legal p m) : ¬Dense (apply p m) := by
  intro ha
  have := (edge_iff hp hd m).mpr ⟨hl, ha⟩
  simp [edge, check] at this


/-- Simple board update used in the reduced graph. -/
def play (p : Position) (m : Move) : Position where
  board := setSq (setSq p.board m.src none) m.dst (p.board m.src)
  turn := p.turn.opp
  castling := newCastling p.castling m
  ep := none

theorem Quiet.play_eq {p : Position} {m : Move} (q : Quiet p m) :
    play p m = apply p m := by
  obtain ⟨k, hs, board, kind⟩ := q.move
  have ep : newEp p m = none := by
    rcases kind with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [newEp, hs]
  simp only [play, apply, hs, ep, board, mv]

inductive Visit : Position → Prop
  | start : Visit initial
  | step {p m} : Visit p → edge p m = true → Visit (play p m)

/-- No omitted discoveries and no spurious discoveries in the reduced graph. -/
theorem visit_iff (p : Position) : Visit p ↔ Reachable p ∧ Dense p := by
  constructor
  · intro hv
    induction hv with
    | start => exact ⟨.start, by decide +kernel, start.home⟩
    | @step p m _ he ih =>
      obtain ⟨hl, hd⟩ := (edge_iff ih.1 ih.2 m).mp he
      rw [((classify ih.1 hl hd).2.1).play_eq]
      exact ⟨.step ih.1 hl, hd⟩
  · rintro ⟨hp, hd⟩
    induction hp with
    | start => exact .start
    | @step p m hp hl ih =>
      obtain ⟨before, q, _⟩ := classify hp hl hd
      rw [← q.play_eq]
      exact .step (ih before) ((edge_iff hp before m).mpr ⟨hl, hd⟩)

end Chess.HomePawns
