import ChessBound.HomePawns.NoReturn

/-! Remove the mobile men. Even with every other square vacant, the
central pieces cannot escape and the rooks can only switch slots. -/
namespace Chess.HomePawns

def wall : Board := fun s =>
  if rank s = 1 ∨ rank s = 6 ∨
     ((rank s = 0 ∨ rank s = 7) ∧ 2 ≤ file s ∧ file s ≤ 5) then
    initialBoard s
  else none

def slot (c : Color) (s : Sq) : Bool :=
  rank s == homeRank c && (file s ≤ 1 || 6 ≤ file s)

def mobile (s : Sq) (q : Piece) : Bool :=
  q.kind == .knight || (q.kind == .rook && slot q.color s)

structure Layout (b : Board) : Prop where
  fixed : ∀ s q, wall s = some q → b s = some q
  free : ∀ s q, wall s = none → b s = some q → mobile s q = true

/-- Initial squares outside the wall contain only knights and rooks. -/
theorem start : Layout initial.board := by
  constructor
  · intro s q h
    unfold wall at h
    split at h
    · exact h
    · contradiction
  · have test : ∀ s, wall s = none →
        (initialBoard s).all (mobile s) = true := by decide +kernel
    intro s q he hq
    have h := test s he
    change initialBoard s = some q at hq
    rw [hq] at h
    exact h

theorem Layout.vacant {b : Board} (hb : Layout b) {s : Sq} (h : b s = none) :
    wall s = none := by
  cases e : wall s with
  | none => rfl
  | some q => rw [hb.fixed s q e] at h; contradiction

/-- Both castling paths require one of the occupied bishop squares. -/
theorem no_castle {p : Position} (hb : Layout p.board) (m : Move) :
    isCastle p m = false := by
  suffices h : ∀ c, isEmptyAt p.board 5 (homeRank c) = false ∧
      isEmptyAt p.board 2 (homeRank c) = false by
    apply Bool.eq_false_iff.mpr
    intro e
    rcases (isCastle_spec e).2.2.2 with a | a
    · exact Bool.false_ne_true ((h p.turn).1.symm.trans a.2.2.1)
    · exact Bool.false_ne_true ((h p.turn).2.symm.trans a.2.2.1)
  intro c
  cases c with
  | white =>
    change (p.board 5 == none) = false ∧ (p.board 2 == none) = false
    rw [hb.fixed 5 ⟨.white,.bishop⟩ rfl, hb.fixed 2 ⟨.white,.bishop⟩ rfl]
    exact ⟨rfl, rfl⟩
  | black =>
    change (p.board 61 == none) = false ∧ (p.board 58 == none) = false
    rw [hb.fixed 61 ⟨.black,.bishop⟩ rfl, hb.fixed 58 ⟨.black,.bishop⟩ rfl]
    exact ⟨rfl, rfl⟩

private theorem slide {b : Board} (hb : Layout b) {ds : List (Int × Int)} {s t : Sq}
    (h : slideOk b ds s t) : slideOk wall ds s t := by
  simp only [slideOk, List.any_eq_true, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at *
  obtain ⟨dir, mem, hit, clear⟩ := h
  exact ⟨dir, mem, hit, fun x hx => hb.vacant (clear x hx)⟩

def travel (k : Kind) (s t : Sq) : Bool :=
  match k with
  | .pawn => false
  | .knight => knightDirs.any fun d => shift s d == some t
  | .bishop => slideOk wall bishopDirs s t
  | .rook => slideOk wall rookDirs s t
  | .queen => slideOk wall kingDirs s t
  | .king => kingDirs.any fun d => shift s d == some t

theorem possible {p : Position} {m : Move} {k : Kind} (hb : Layout p.board)
    (hl : pseudoLegal p m) (hs : p.board m.src = some ⟨p.turn,k⟩) (hk : k ≠ .pawn) :
    travel k m.src m.dst := by
  unfold pseudoLegal at hl
  rw [hs] at hl
  cases k <;> simp only [Bool.and_eq_true, no_castle hb m, Bool.or_false] at hl
  · contradiction
  · exact hl.2.2
  · exact slide hb hl.2.2
  · exact slide hb hl.2.2
  · exact slide hb hl.2.2
  · exact hl.2.2

set_option maxHeartbeats 5000000 in
/-- No nonpawn on the wall has a destination outside it. -/
theorem stuck {s t : Sq} {q : Piece} (hs : wall s = some q) (ht : wall t = none)
    (h : travel q.kind s t) : False := by
  have test : ∀ x : Sq, (wall x).all (fun a =>
      allSq.all fun y => (wall y).isSome || !travel a.kind x y) = true := by
    decide +kernel
  have f := test s
  rw [hs] at f
  change (allSq.all fun y => (wall y).isSome || !travel q.kind s y) = true at f
  have bad := List.all_eq_true.mp f t (mem_allSq t)
  simp [ht, h] at bad

def paired (s t : Sq) : Bool := t.val == (s.val ^^^ 1)

set_option maxHeartbeats 5000000 in
/-- A rook can only toggle a↔b or g↔h on its own rank. -/
theorem rook_step {s t : Sq} {c : Color} (hs : slot c s) (ht : wall t = none)
    (h : travel .rook s t) : slot c t = true ∧ paired s t = true := by
  have test : ∀ a : Color, ∀ x : Sq, slot a x = true →
      ∀ y : Sq, wall y = none → travel .rook x y = true →
        slot a y = true ∧ paired x y = true := by
    intro a; cases a <;> decide +kernel
  exact test c s hs t ht h

end Chess.HomePawns
