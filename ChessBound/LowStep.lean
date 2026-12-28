import ChessBound.Rules

/-!
# Quiet moves with a hidden tempo

Tools for the lower bound. Both kings stand in a corner behind three men of their own,
so no other man can attack them, except a knight on two squares that enemy knights avoid.
Each side has a rook that goes back and forth between two neighbouring squares. With
these tempo rooks any other man can make several moves in a row.
-/

namespace Chess.Low

def noC : Castling := ⟨false, false, false, false⟩

/-- Squares on which a man may stand: knights do not attack the enemy king in its corner. -/
def nk : Color → Kind → Sq → Bool
  | _, .king, _ => false
  | .white, .knight, s => s != 50 && s != 41
  | .black, .knight, s => s != 13 && s != 22
  | _, _, _ => true

/-- White king h1 behind g1, g2, h2 and Black king a8 behind b8, a7, b7. -/
structure Safe (b : Board) : Prop where
  wk : b 7 = some ⟨.white, .king⟩
  w1 : ∃ k, b 6 = some ⟨.white, k⟩
  w2 : ∃ k, b 14 = some ⟨.white, k⟩
  w3 : ∃ k, b 15 = some ⟨.white, k⟩
  bk : b 56 = some ⟨.black, .king⟩
  b1 : ∃ k, b 57 = some ⟨.black, k⟩
  b2 : ∃ k, b 48 = some ⟨.black, k⟩
  b3 : ∃ k, b 49 = some ⟨.black, k⟩
  ok : ∀ s c k, b s = some ⟨c, k⟩ → s ≠ 7 → s ≠ 56 → nk c k s = true

theorem kingSafe_of (b : Board) (c : Color) (s : Sq)
    (h1 : ∀ t, b t = some ⟨c, .king⟩ → t = s) (h2 : attacked b c.opp s = false) :
    kingSafe b c = true := by
  simp only [kingSafe, List.all_eq_true]
  intro t _
  by_cases h : b t = some ⟨c, .king⟩
  · have := h1 t h; subst this; simp [h2]
  · simp [h]

theorem Safe.white {b : Board} (h : Safe b) : kingSafe b .white = true := by
  refine kingSafe_of b .white 7 ?_ ?_
  · intro t ht
    by_cases h7 : t = 7
    · exact h7
    · by_cases h8 : t = 56
      · subst h8; rw [h.bk] at ht; simp at ht
      · have := h.ok t _ _ ht h7 h8; simp [nk] at this
  · obtain ⟨k1, e1⟩ := h.w1
    obtain ⟨k2, e2⟩ := h.w2
    obtain ⟨k3, e3⟩ := h.w3
    have n1 : b 13 ≠ some ⟨.black, .knight⟩ := fun e => by
      have := h.ok 13 _ _ e (by decide) (by decide); simp [nk] at this
    have n2 : b 22 ≠ some ⟨.black, .knight⟩ := fun e => by
      have := h.ok 22 _ _ e (by decide) (by decide); simp [nk] at this
    have r : ∀ d ∈ kingDirs, ray 7 d = [] ∨ ∃ l, ray 7 d = 6 :: l ∨ ray 7 d = 14 :: l ∨
        ray 7 d = 15 :: l := by
      intro d hd
      simp only [kingDirs, rookDirs, bishopDirs, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact .inl (by decide +kernel)
      · exact .inr ⟨[5, 4, 3, 2, 1, 0], .inl (by decide +kernel)⟩
      · exact .inr ⟨[23, 31, 39, 47, 55, 63], .inr (.inr (by decide +kernel))⟩
      · exact .inl (by decide +kernel)
      · exact .inl (by decide +kernel)
      · exact .inl (by decide +kernel)
      · exact .inr ⟨[21, 28, 35, 42, 49, 56], .inr (.inl (by decide +kernel))⟩
      · exact .inl (by decide +kernel)
    have f : ∀ d ∈ kingDirs, ∀ k, firstMan b (ray 7 d) ≠ some ⟨.black, k⟩ := by
      intro d hd k
      rcases r d hd with e | ⟨l, e | e | e⟩ <;> simp [e, firstMan, e1, e2, e3]
    have s1 : ∀ d ∈ knightDirs, shift 7 d = none ∨ shift 7 d = some 13 ∨ shift 7 d = some 22 := by
      decide +kernel
    have s2 : ∀ d ∈ kingDirs, shift 7 d = none ∨ shift 7 d = some 6 ∨ shift 7 d = some 14 ∨
        shift 7 d = some 15 := by
      decide +kernel
    have s3 : ∀ d ∈ [((1 : Int), -fwd .black), (-1, -fwd .black)],
        shift 7 d = none ∨ shift 7 d = some 14 := by
      decide +kernel
    simp only [attacked, Color.opp, Bool.or_eq_false_iff, List.any_eq_false]
    refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · intro d hd; rcases s1 d hd with e | e | e <;> simp [e, n1, n2]
    · intro d hd; rcases s2 d hd with e | e | e | e <;> simp [e, e1, e2, e3]
    · intro d hd; rcases s3 d hd with e | e <;> simp [e, e2]
    · intro d hd
      have := f d (by simp only [kingDirs, List.mem_append]; exact .inl hd)
      simp [this]
    · intro d hd
      have := f d (by simp only [kingDirs, List.mem_append]; exact .inr hd)
      simp [this]

theorem Safe.black {b : Board} (h : Safe b) : kingSafe b .black = true := by
  refine kingSafe_of b .black 56 ?_ ?_
  · intro t ht
    by_cases h8 : t = 56
    · exact h8
    · by_cases h7 : t = 7
      · subst h7; rw [h.wk] at ht; simp at ht
      · have := h.ok t _ _ ht h7 h8; simp [nk] at this
  · obtain ⟨k1, e1⟩ := h.b1
    obtain ⟨k2, e2⟩ := h.b2
    obtain ⟨k3, e3⟩ := h.b3
    have n1 : b 50 ≠ some ⟨.white, .knight⟩ := fun e => by
      have := h.ok 50 _ _ e (by decide) (by decide); simp [nk] at this
    have n2 : b 41 ≠ some ⟨.white, .knight⟩ := fun e => by
      have := h.ok 41 _ _ e (by decide) (by decide); simp [nk] at this
    have r : ∀ d ∈ kingDirs, ray 56 d = [] ∨ ∃ l, ray 56 d = 57 :: l ∨ ray 56 d = 48 :: l ∨
        ray 56 d = 49 :: l := by
      intro d hd
      simp only [kingDirs, rookDirs, bishopDirs, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact .inr ⟨[58, 59, 60, 61, 62, 63], .inl (by decide +kernel)⟩
      · exact .inl (by decide +kernel)
      · exact .inl (by decide +kernel)
      · exact .inr ⟨[40, 32, 24, 16, 8, 0], .inr (.inl (by decide +kernel))⟩
      · exact .inl (by decide +kernel)
      · exact .inr ⟨[42, 35, 28, 21, 14, 7], .inr (.inr (by decide +kernel))⟩
      · exact .inl (by decide +kernel)
      · exact .inl (by decide +kernel)
    have f : ∀ d ∈ kingDirs, ∀ k, firstMan b (ray 56 d) ≠ some ⟨.white, k⟩ := by
      intro d hd k
      rcases r d hd with e | ⟨l, e | e | e⟩ <;> simp [e, firstMan, e1, e2, e3]
    have s1 : ∀ d ∈ knightDirs, shift 56 d = none ∨ shift 56 d = some 50 ∨
        shift 56 d = some 41 := by
      decide +kernel
    have s2 : ∀ d ∈ kingDirs, shift 56 d = none ∨ shift 56 d = some 57 ∨
        shift 56 d = some 48 ∨ shift 56 d = some 49 := by
      decide +kernel
    have s3 : ∀ d ∈ [((1 : Int), -fwd .white), (-1, -fwd .white)],
        shift 56 d = none ∨ shift 56 d = some 49 := by
      decide +kernel
    simp only [attacked, Color.opp, Bool.or_eq_false_iff, List.any_eq_false]
    refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · intro d hd; rcases s1 d hd with e | e | e <;> simp [e, n1, n2]
    · intro d hd; rcases s2 d hd with e | e | e | e <;> simp [e, e1, e2, e3]
    · intro d hd; rcases s3 d hd with e | e <;> simp [e, e3]
    · intro d hd
      have := f d (by simp only [kingDirs, List.mem_append]; exact .inl hd)
      simp [this]
    · intro d hd
      have := f d (by simp only [kingDirs, List.mem_append]; exact .inr hd)
      simp [this]

theorem Safe.both {b : Board} (h : Safe b) (c : Color) : kingSafe b c = true := by
  cases c
  · exact h.white
  · exact h.black

/-- The kings are only at home. -/
theorem Safe.home {b : Board} (h : Safe b) {z : Sq} {c : Color} (hz : b z = some ⟨c, .king⟩) :
    z = match c with | .white => 7 | .black => 56 := by
  by_cases h7 : z = 7
  · subst h7; rw [h.wk] at hz; cases hz; rfl
  · by_cases h8 : z = 56
    · subst h8; rw [h.bk] at hz; cases hz; rfl
    · have := h.ok z _ _ hz h7 h8; simp [nk] at this

/-- A man may be put on an empty square. -/
theorem Safe.set {b : Board} (h : Safe b) {y : Sq} {c : Color} {k : Kind} (hy : b y = none)
    (hk : nk c k y = true) : Safe (setSq b y (some ⟨c, k⟩)) := by
  have g : ∀ t q, b t = some q → setSq b y (some ⟨c, k⟩) t = some q := by
    intro t q ht
    have : t ≠ y := by rintro rfl; rw [hy] at ht; cases ht
    simp [setSq, this, ht]
  refine ⟨g _ _ h.wk, ?_, ?_, ?_, g _ _ h.bk, ?_, ?_, ?_, ?_⟩
  · exact h.w1.imp fun _ => g _ _
  · exact h.w2.imp fun _ => g _ _
  · exact h.w3.imp fun _ => g _ _
  · exact h.b1.imp fun _ => g _ _
  · exact h.b2.imp fun _ => g _ _
  · exact h.b3.imp fun _ => g _ _
  · intro s c' k' hs h7 h8
    by_cases e : s = y
    · subst e; simp only [setSq, ite_true, Option.some.injEq, Piece.mk.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs; exact hk
    · simp only [setSq, e, ite_false] at hs; exact h.ok s _ _ hs h7 h8

/-! ## Quiet moves -/

/-- Geometry of a quiet move; `f` is empty only on squares that are known to be empty. -/
def geo (f : Board) (c : Color) (k : Kind) (x y : Sq) (pr : Option Kind) : Bool :=
  match k with
  | .pawn => (if rank y == lastRank c then isPromo pr else pr == none) &&
      shift x (0, fwd c) == some y
  | .knight => pr == none && knightDirs.any fun d => shift x d == some y
  | .bishop => pr == none && slideOk f bishopDirs x y
  | .rook => pr == none && slideOk f rookDirs x y
  | .queen => pr == none && slideOk f kingDirs x y
  | .king => false

theorem slide_mono {f b : Board} (h : ∀ s, f s = none → b s = none) {ds : List (Int × Int)}
    {x y : Sq} (hs : slideOk f ds x y = true) : slideOk b ds x y = true := by
  simp only [slideOk, List.any_eq_true, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hs ⊢
  obtain ⟨d, hd, h1, h2⟩ := hs
  exact ⟨d, hd, h1, fun s hs => h s (h2 s hs)⟩

theorem geo_pseudo {p : Position} {f : Board} {c : Color} {k : Kind} {x y : Sq}
    {pr : Option Kind} (ht : p.turn = c) (hx : p.board x = some ⟨c, k⟩)
    (hy : p.board y = none) (hf : ∀ s, f s = none → p.board s = none)
    (hg : geo f c k x y pr = true) : pseudoLegal p ⟨x, y, pr⟩ = true := by
  subst ht
  cases k <;> simp only [geo, Bool.and_eq_true, Bool.false_eq_true] at hg <;>
    simp only [pseudoLegal, hx, hy, Option.any, beq_self_eq_true, Bool.not_false,
      Bool.true_and, Bool.and_eq_true]
  · simp only [pawnOk, Bool.and_eq_true, hy]
    exact ⟨hg.1, by simp only [beq_iff_eq] at hg; simp [hg.2]⟩
  · exact hg
  · exact ⟨hg.1, slide_mono hf hg.2⟩
  · exact ⟨hg.1, slide_mono hf hg.2⟩
  · exact ⟨hg.1, slide_mono hf hg.2⟩

theorem push_file : ∀ (c : Color) (x y : Sq), shift x (0, fwd c) = some y → file x = file y := by
  have : ∀ (x : Sq) (r : Int), r = 1 ∨ r = -1 → ∀ y, shift x (0, r) = some y →
      file x = file y := by
    have : ∀ (x : Sq), ∀ r ∈ [(1 : Int), -1], (shift x (0, r)).all (fun y => file x == file y) := by
      decide +kernel
    intro x r hr y hy
    have := this x r (by simpa using hr)
    simpa [hy] using this
  intro c x y h
  exact this x _ (by cases c <;> simp [fwd]) y h

theorem push_two : ∀ (c : Color) (x y : Sq), shift x (0, fwd c) = some y →
    shift x (0, 2 * fwd c) ≠ some y := by
  have : ∀ (x : Sq), ∀ r ∈ [(1 : Int), -1],
      (shift x (0, r)).all (fun y => shift x (0, 2 * r) != some y) := by
    decide +kernel
  intro c x y h
  have := this x (fwd c) (by cases c <;> simp [fwd])
  simpa [h] using this

theorem geo_board {p : Position} {f : Board} {c : Color} {k : Kind} {x y : Sq}
    {pr : Option Kind} (hx : p.board x = some ⟨c, k⟩) (hg : geo f c k x y pr = true) :
    moveBoard p ⟨x, y, pr⟩ = setSq (setSq p.board x none) y (some ⟨c, pr.getD k⟩) := by
  cases k <;> simp only [geo, Bool.and_eq_true, Bool.false_eq_true, beq_iff_eq] at hg
  · have := push_file c x y hg.2
    cases pr <;> simp [moveBoard, hx, this]
  all_goals
    obtain ⟨rfl, -⟩ := hg
    simp [moveBoard, hx]

theorem geo_ep {p : Position} {f : Board} {c : Color} {k : Kind} {x y : Sq}
    {pr : Option Kind} (ht : p.turn = c) (hx : p.board x = some ⟨c, k⟩)
    (hg : geo f c k x y pr = true) : newEp p ⟨x, y, pr⟩ = none := by
  subst ht
  by_cases hk : k = .pawn
  · subst hk
    simp only [geo, Bool.and_eq_true, beq_iff_eq] at hg
    have := push_two _ x y hg.2
    simp [newEp, this]
  · simp [newEp, hx, hk]

theorem quiet1 {B : Board} {f : Board} {c : Color} {k : Kind} {x y : Sq} {pr : Option Kind}
    (hr : Reachable ⟨B, c, noC, none⟩) (hx : B x = some ⟨c, k⟩) (hy : B y = none)
    (hf : ∀ s, f s = none → B s = none) (hg : geo f c k x y pr = true)
    (hs : kingSafe (setSq (setSq B x none) y (some ⟨c, pr.getD k⟩)) c = true) :
    Reachable ⟨setSq (setSq B x none) y (some ⟨c, pr.getD k⟩), c.opp, noC, none⟩ := by
  have h1 := geo_pseudo (p := ⟨B, c, noC, none⟩) rfl hx hy hf hg
  have h2 := geo_board (p := ⟨B, c, noC, none⟩) hx hg
  have h3 := geo_ep (p := ⟨B, c, noC, none⟩) rfl hx hg
  have := Reachable.step (m := ⟨x, y, pr⟩) hr (by rw [legal, h1, h2]; exact hs)
  have e : apply ⟨B, c, noC, none⟩ ⟨x, y, pr⟩ =
      ⟨setSq (setSq B x none) y (some ⟨c, pr.getD k⟩), c.opp, noC, none⟩ := by
    simp only [apply, h2, h3]
    simp [newCastling, noC]
  rwa [e] at this

end Chess.Low
