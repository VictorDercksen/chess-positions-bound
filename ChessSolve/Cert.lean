import ChessSolve.Game

/-! # Checkable certificates for forced wins

A certificate is a strategy tree. Every node stores the position as one number, so that the kernel never
has to look through a chain of earlier moves. -/

namespace Chess

/-! ## A cheap geometric filter for moves -/

def dist (a b : Nat) : Nat := (a - b) + (b - a)

/-- Can a man of this kind go from `s` to `d` on some board? (May accept too much.) -/
def reach (k : Kind) (s d : Sq) : Bool :=
  let x := dist (file s) (file d)
  let y := dist (rank s) (rank d)
  match k with
  | .pawn => x.ble 1 && y.ble 2
  | .knight => x * y == 2
  | .bishop => x == y
  | .rook => x == 0 || y == 0
  | .queen => x == y || x == 0 || y == 0
  | .king => x.ble 2 && y.ble 1

theorem ray_reach {ds : List (Int × Int)} {k : Kind}
    (h : (allSq.all fun s => ds.all fun e => (ray s e).all (reach k s)) = true)
    {b s d} (hs : slideOk b ds s d = true) : reach k s d = true := by
  obtain ⟨e, he, h1⟩ := List.any_eq_true.1 hs
  have h1 := (Bool.and_eq_true _ _ ▸ h1).1
  have hm : d ∈ ray s e := by simpa using h1
  exact List.all_eq_true.1
    (List.all_eq_true.1 (List.all_eq_true.1 h s (List.mem_finRange _)) e he) d hm

theorem shift_reach {ds : List (Int × Int)} {k : Kind}
    (h : (allSq.all fun s => ds.all fun e => (shift s e).all (reach k s)) = true)
    {s d e} (he : e ∈ ds) (hs : shift s e = some d) : reach k s d = true := by
  have := List.all_eq_true.1 (List.all_eq_true.1 h s (List.mem_finRange _)) e he
  rw [hs] at this; simpa using this

theorem anyShift_reach {ds : List (Int × Int)} {k : Kind}
    (h : (allSq.all fun s => ds.all fun e => (shift s e).all (reach k s)) = true)
    {s d} (hs : (ds.any fun e => shift s e == some d) = true) : reach k s d = true := by
  obtain ⟨e, he, h1⟩ := List.any_eq_true.1 hs
  exact shift_reach h he (by simpa using h1)

theorem castle_reach {p m} (h : isCastle p m = true) : reach .king m.src m.dst = true := by
  simp only [isCastle, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have hf : file m.dst = 6 ∨ file m.dst = 2 := by
    rcases h4 with h4 | h4
    · exact .inl h4.1.1.1.1.1
    · exact .inr h4.1.1.1.1.1.1
  have hr : dist (rank m.src) (rank m.dst) = 0 := by rw [h1, h3]; simp [dist]
  simp only [reach, hr, h2]
  rcases hf with hf | hf <;> rw [hf] <;> decide

theorem pawn_reach {p m} (h : pawnOk p m = true) : reach .pawn m.src m.dst = true := by
  have key : ∀ c : Color, (allSq.all fun s =>
      [((0 : Int), fwd c), (0, 2 * fwd c), (1, fwd c), (-1, fwd c)].all fun e =>
        (shift s e).all (reach .pawn s)) = true := by
    intro c; cases c <;> decide +kernel
  simp only [pawnOk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  rcases h.2 with (h | h) | h
  · exact shift_reach (key p.turn) (by simp) h.1
  · exact shift_reach (key p.turn) (e := (0, 2 * fwd p.turn)) (by simp) h.1.1.2
  · rcases h.1 with h | h
    · exact shift_reach (key p.turn) (e := (1, fwd p.turn)) (by simp) h
    · exact shift_reach (key p.turn) (e := (-1, fwd p.turn)) (by simp) h

theorem legal_reach {p m} (h : legal p m = true) :
    ∃ q, p.board m.src = some q ∧ q.color = p.turn ∧ reach q.kind m.src m.dst = true := by
  simp only [legal, pseudoLegal, Bool.and_eq_true] at h
  cases hb : p.board m.src with
  | none => rw [hb] at h; simp at h
  | some q =>
    obtain ⟨c, k⟩ := q
    rw [hb] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    refine ⟨_, rfl, h.1.1.1, ?_⟩
    have h2 := h.1.2
    cases k with
    | pawn => exact pawn_reach h2
    | knight => simp only [Bool.and_eq_true] at h2; exact anyShift_reach (k := .knight) (by decide +kernel) h2.2
    | bishop => simp only [Bool.and_eq_true] at h2; exact ray_reach (k := .bishop) (by decide +kernel) h2.2
    | rook => simp only [Bool.and_eq_true] at h2; exact ray_reach (k := .rook) (by decide +kernel) h2.2
    | queen => simp only [Bool.and_eq_true] at h2; exact ray_reach (k := .queen) (by decide +kernel) h2.2
    | king =>
      simp only [Bool.and_eq_true, Bool.or_eq_true] at h2
      rcases h2.2 with h3 | h3
      · exact anyShift_reach (k := .king) (by decide +kernel) h3
      · exact castle_reach h3

/-- Test all moves of the side to move. -/
def allLegal (p : Position) (f : Move → Bool) : Bool :=
  allSq.all fun s =>
    match p.board s with
    | none => true
    | some q => !(q.color == p.turn) || allSq.all fun d =>
        !reach q.kind s d || allKinds.all fun k => !legal p ⟨s, d, k⟩ || f ⟨s, d, k⟩

theorem allLegal_spec {p f} (h : allLegal p f = true) (m : Move) (hl : legal p m = true) :
    f m = true := by
  obtain ⟨q, hb, hc, hr⟩ := legal_reach hl
  have hs := List.all_eq_true.1 h m.src (List.mem_finRange _)
  simp only [hb, hc, beq_self_eq_true, Bool.not_true, Bool.false_or] at hs
  have h2 := List.all_eq_true.1 hs m.dst (List.mem_finRange _)
  simp only [hr, Bool.not_true, Bool.false_or] at h2
  have h3 := List.all_eq_true.1 h2 m.promo (mem_allKinds _)
  have e : (⟨m.src, m.dst, m.promo⟩ : Move) = m := rfl
  rw [e, hl] at h3
  simpa using h3

/-! ## Positions stored as numbers -/

/-- 1 to 6: white P N B R Q K; 7 to 12: black. -/
def decode (n : Nat) : Option Piece :=
  match n with
  | 1 => some ⟨.white, .pawn⟩ | 2 => some ⟨.white, .knight⟩ | 3 => some ⟨.white, .bishop⟩
  | 4 => some ⟨.white, .rook⟩ | 5 => some ⟨.white, .queen⟩ | 6 => some ⟨.white, .king⟩
  | 7 => some ⟨.black, .pawn⟩ | 8 => some ⟨.black, .knight⟩ | 9 => some ⟨.black, .bishop⟩
  | 10 => some ⟨.black, .rook⟩ | 11 => some ⟨.black, .queen⟩ | 12 => some ⟨.black, .king⟩
  | _ => none

/-- One hexadecimal digit per square, a1 lowest. -/
structure Raw where
  code : Nat
  turn : Color
  castling : Castling
  ep : Option Sq

def Raw.pos (r : Raw) : Position :=
  { board := fun s => decode (r.code / 16 ^ s.val % 16), turn := r.turn,
    castling := r.castling, ep := r.ep }

def same (p : Position) (r : Raw) : Bool :=
  (allSq.all fun s => p.board s == r.pos.board s) && p.turn == r.turn &&
    p.castling == r.castling && p.ep == r.ep

theorem same_eq {p r} (h : same p r = true) : p = r.pos := by
  simp only [same, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  cases p with
  | mk b t c e =>
    have hb : b = r.pos.board := funext fun s => by
      have := List.all_eq_true.1 h1 s (List.mem_finRange _)
      simpa using this
    simp only at h2 h3 h4
    subst h2; subst h3; subst h4; rw [hb]; rfl

/-! ## Certificates -/

/-- A strategy tree: checkmate, the winner's move, or an answer to every move of the loser.
Each move comes with the position after it. -/
inductive Cert
  | mate
  | move (m : Move) (r : Raw) (t : Cert)
  | reply (l : List (Move × Raw × Cert))

mutual
/-- `check c t p`: the tree `t` proves that `c` wins from `p`. -/
def check (c : Color) : Cert → Raw → Bool
  | .mate, p => p.turn == c.opp && !kingSafe p.pos.board p.turn && allLegal p.pos fun _ => false
  | .move m r t, p => p.turn == c && legal p.pos m && same (apply p.pos m) r && check c t r
  | .reply l, p => p.turn == c.opp && checkAny c l p &&
      allLegal p.pos fun m => l.any fun x => x.1 == m
/-- Every listed move is legal and answered; the list is not empty. -/
def checkAny (c : Color) : List (Move × Raw × Cert) → Raw → Bool
  | [], _ => false
  | [(m, r, t)], p => legal p.pos m && same (apply p.pos m) r && check c t r
  | (m, r, t) :: y :: l, p =>
      legal p.pos m && same (apply p.pos m) r && check c t r && checkAny c (y :: l) p
end

mutual
/-- A tree that passes the check proves a forced win. -/
theorem check_sound (c : Color) : ∀ (t : Cert) (p : Raw), check c t p = true → Wins c p.pos
  | .mate, p, h => by
    simp only [check, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
    refine .mate h.1.1 ⟨fun m => ?_, h.1.2⟩
    cases hl : legal p.pos m with
    | false => rfl
    | true => have := allLegal_spec h.2 m hl; cases this
  | .move m r t, p, h => by
    simp only [check, Bool.and_eq_true, beq_iff_eq] at h
    exact .move h.1.1.1 h.1.1.2 (same_eq h.1.2 ▸ check_sound c t r h.2)
  | .reply l, p, h => by
    simp only [check, Bool.and_eq_true, beq_iff_eq] at h
    have hs := checkAny_sound c l p h.1.2
    refine .reply h.1.1 hs.1 fun m hl => ?_
    obtain ⟨x, hx, e⟩ := List.any_eq_true.1 (allLegal_spec h.2 m hl)
    have e : x.1 = m := by simpa using e
    rw [← e]; exact hs.2 x hx
theorem checkAny_sound (c : Color) : ∀ (l : List (Move × Raw × Cert)) (p : Raw),
    checkAny c l p = true →
      (∃ m, legal p.pos m = true) ∧ ∀ x ∈ l, Wins c (apply p.pos x.1)
  | [], _, h => by simp [checkAny] at h
  | [(m, r, t)], p, h => by
    simp only [checkAny, Bool.and_eq_true] at h
    refine ⟨⟨m, h.1.1⟩, fun y hy => ?_⟩
    rw [List.mem_singleton.1 hy]; exact same_eq h.1.2 ▸ check_sound c t r h.2
  | (m, r, t) :: y :: l, p, h => by
    simp only [checkAny, Bool.and_eq_true] at h
    refine ⟨⟨m, h.1.1.1⟩, fun z hz => ?_⟩
    cases List.mem_cons.1 hz with
    | inl e => rw [e]; exact same_eq h.1.1.2 ▸ check_sound c t r h.1.2
    | inr e => exact (checkAny_sound c (y :: l) p h.2).2 z e
end

end Chess
