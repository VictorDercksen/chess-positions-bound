import ChessBound.Invariant

/-! The home-pawn class is closed under taking reachable predecessors. -/
namespace Chess.HomePawns

def Home (b : Board) : Prop :=
  ∀ c s, rank s = pawnRank c → b s = some ⟨c, .pawn⟩

def Dense (p : Position) : Prop := men p.board = 32 ∧ Home p.board

/-- The two home ranks are exactly the predicates in the C10 challenge. -/
theorem dense_iff (p : Position) : Dense p ↔
    allSq.countP (fun s => (p.board s).isSome) = 32 ∧
    (∀ s : Sq, rank s = 1 → p.board s = some ⟨.white, .pawn⟩) ∧
    (∀ s : Sq, rank s = 6 → p.board s = some ⟨.black, .pawn⟩) := by
  exact ⟨fun h => ⟨h.1, h.2 .white, h.2 .black⟩,
    fun h => ⟨h.1, by intro c; cases c; exact h.2.1; exact h.2.2⟩⟩

private theorem single {b : Board} {s d : Sq} {c : Color} {k : Kind}
    (hs : b s = some ⟨c,k⟩) (ne : s ≠ d) (q : Piece) :
    men (mv b s d q) + (b d).isSome.toNat = men b :=
  mv_men (by rw [hs]; rfl) ne

/-- Across every legal move the population can only decrease. -/
theorem population {p : Position} {m : Move} (hp : Reachable p) (hl : legal p m) :
    men (apply p m).board ≤ men p.board := by
  obtain ⟨sh, hd⟩ := shape (reachable_inv hp) (show pseudoLegal p m from by simp only [legal, Bool.and_eq_true] at hl; exact hl.1)
  have ne := sh.ne hd
  change men (moveBoard p m) ≤ _
  cases sh with
  | plain k _ hs _ e | push k hs _ _ _ e | capture k _ hs _ _ _ e =>
    rw [e]; exact Nat.le.intro (single hs ne _)
  | double _ hs _ _ _ _ _ e =>
    rw [e]; exact Nat.le.intro (single hs ne _)
  | castle r t hs _ hr ht _ _ _ _ _ hrd _ e =>
    have hrs : r ≠ m.src := by rintro h; rw [h, hs] at hr; cases hr
    have hrt : r ≠ t := by rintro h; rw [h, ht] at hr; cases hr
    have keep : mv p.board m.src m.dst ⟨p.turn,.king⟩ r = some ⟨p.turn,.rook⟩ :=
      by rw [mv_ne _ _ hrs hrd, hr]
    rw [e]
    exact Nat.le_trans (Nat.le.intro (single keep hrt _)) (Nat.le.intro (single hs ne _))
  | enPassant cap hs _ hc _ _ e =>
    have hsc : m.src ≠ cap := by
      intro h; rw [h, hc] at hs; cases a : p.turn <;> simp [a, Color.opp] at hs
    have keep := (setSq_ne p.board none hsc).trans hs
    rw [e]
    exact Nat.le_trans (Nat.le.intro (single keep ne _))
      (Nat.le.intro (rm_pawn hc p.turn).2.2.2)

/-- Reachable boards have at most the initial 32 occupants. -/
theorem cap {p : Position} (hp : Reachable p) : men p.board ≤ 32 := by
  induction hp with
  | start => decide
  | step h l ih => exact Nat.le_trans (population h l) ih

private theorem undo {b : Board} {s d : Sq} {c : Color} {k : Kind}
    (h : Home (mv b s d ⟨c,k⟩)) (away : k = .pawn → rank d ≠ pawnRank c) :
    Home b := by
  intro a x hx
  have hx' := h a x hx
  by_cases hd : x = d
  · subst x
    rw [mv_dst] at hx'
    cases hx'
    exact absurd hx (away rfl)
  by_cases hs : x = s
  · simp [mv, setSq, hd, ← hs] at hx'
  rwa [mv_ne _ _ hs hd] at hx'

private theorem forward {s d : Sq} {c : Color} {x y : Int}
    (hs : 1 ≤ rank s ∧ rank s ≤ 6) (h : shift s (x,y) = some d)
    (hy : y = fwd c ∨ y = 2 * fwd c) : rank d ≠ pawnRank c := by
  rw [shift_eq] at h
  cases c <;> simp only [fwd, pawnRank] at * <;> omega

/-- A pawn standing on its own home rank could not have just arrived. -/
theorem home_before {p : Position} {m : Move} (hp : Reachable p) (hl : legal p m)
    (h : Home (apply p m).board) : Home p.board := by
  have inv := reachable_inv hp
  change Home (moveBoard p m) at h
  cases (shape inv (show pseudoLegal p m from by simp only [legal, Bool.and_eq_true] at hl; exact hl.1)).1 with
  | plain _ hk _ _ e => rw [e] at h; exact undo h (fun eq => absurd eq hk)
  | castle _ _ _ _ _ _ _ _ _ _ _ _ _ e =>
    rw [e] at h; exact undo (undo h nofun) nofun
  | push _ hs _ step _ e =>
    rw [e] at h; exact undo h fun _ => forward (inv.board.pawnRanks _ _ hs) step (.inl rfl)
  | double _ hs _ _ _ _ step e =>
    rw [e] at h; exact undo h fun _ => forward (inv.board.pawnRanks _ _ hs) step (.inr rfl)
  | capture _ _ hs _ step _ e =>
    rw [e] at h
    rcases step with st | st <;> exact undo h fun _ =>
      forward (inv.board.pawnRanks _ _ hs) st (.inl rfl)
  | enPassant cap hs _ _ step _ e =>
    rw [e] at h
    have h' : Home (setSq p.board cap none) := by
      rcases step with st | st <;> exact undo h fun _ =>
        forward (inv.board.pawnRanks _ _ hs) st (.inl rfl)
    intro c x hx
    have a := h' c x hx
    by_cases eq : x = cap
    · rw [eq, setSq_same] at a; contradiction
    rwa [setSq_ne _ _ eq] at a

/-- Every reachable predecessor of a member is itself a member. -/
theorem no_return {p : Position} {m : Move} (hp : Reachable p) (hl : legal p m)
    (h : Dense (apply p m)) : Dense p := by
  have := population hp hl
  have := cap hp
  exact ⟨by have := h.1; omega, home_before hp hl h.2⟩

/-- A recorded en passant target requires a vacant pawn home square. -/
theorem no_ep {p : Position} (hp : Reachable p) (h : Home p.board) : p.ep = none := by
  cases e : p.ep with
  | none => rfl
  | some s =>
    obtain ⟨_, x, _, _, hx, _, _, he, _⟩ := (reachable_inv hp).ep s e
    rw [h _ _ hx] at he
    contradiction

end Chess.HomePawns
