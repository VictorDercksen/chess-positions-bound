import ChessSolve.Bare

/-! # A draw proved by two safe sets

White: Kd6, pawn a6. Black: Kb8. White to move. Black reaches the corner a8 and White cannot make
progress. Black holds with 67 listed positions and the rule "White has only a king". White holds because
Black has only a king. Mate is still possible with help (`mate_possible`), so this is not a dead position. -/

namespace Chess
open Box

/-- White to move. -/
def tableW : List Raw := [
  ⟨0xc000000010000000000000006000000000000000000000000, .white, ⟨false, false, false, false⟩, none⟩,
  ⟨0xc000000010000000000000060000000000000000000000000, .white, ⟨false, false, false, false⟩, none⟩,
  ⟨0xc000000010000000000000600000000000000000000000000, .white, ⟨false, false, false, false⟩, none⟩,
  ⟨0xc000000010000000600000000000000000000000000000000, .white, ⟨false, false, false, false⟩, none⟩,
  ⟨0xc000000010000006000000000000000000000000000000000, .white, ⟨false, false, false, false⟩, none⟩,
  ⟨0xc000000010000060000000000000000000000000000000000, .white, ⟨false, false, false, false⟩, none⟩,
  ⟨0xc000000010000600000000000000000000000000000000000, .white, ⟨false, false, false, false⟩, none⟩,
  ⟨0xc000000010006000000000000000000000000000000000000, .white, ⟨false, false, false, false⟩, none⟩,
  ⟨0xc000006010000000000000000000000000000000000000000, .white, ⟨false, false, false, false⟩, none⟩,
  ⟨0xc000600010000000000000000000000000000000000000000, .white, ⟨false, false, false, false⟩, none⟩,
  ⟨0x60c000000010000000000000000000000000000000000000000, .white, ⟨false, false, false, false⟩, none⟩,
  ⟨0x600c000000010000000000000000000000000000000000000000, .white, ⟨false, false, false, false⟩, none⟩,
  ⟨0x6000c000000010000000000000000000000000000000000000000, .white, ⟨false, false, false, false⟩, none⟩,
  ⟨0xc00000000000000610000000000000000000000000000000000000000, .white, ⟨false, false, false, false⟩, none⟩,
  ⟨0xc000000000000000010000000600000000000000000000000000000000, .white, ⟨false, false, false, false⟩, none⟩,
  ⟨0xc000000000000000010000006000000000000000000000000000000000, .white, ⟨false, false, false, false⟩, none⟩,
  ⟨0xc000000000000060010000000000000000000000000000000000000000, .white, ⟨false, false, false, false⟩, none⟩]

/-- Black to move, with Black's answer; `none` is stalemate. -/
def tableB : List (Raw × Option Move) := [
  (⟨0xc000000010000000000000000000000060000000000000000, .black, ⟨false, false, false, false⟩, none⟩, some ⟨48, 40, none⟩),
  (⟨0xc000000010000000000000000000000600000000000000000, .black, ⟨false, false, false, false⟩, none⟩, some ⟨48, 40, none⟩),
  (⟨0xc000000010000000000000000000006000000000000000000, .black, ⟨false, false, false, false⟩, none⟩, some ⟨48, 40, none⟩),
  (⟨0xc000000010000000000000000000060000000000000000000, .black, ⟨false, false, false, false⟩, none⟩, some ⟨48, 40, none⟩),
  (⟨0xc000000010000000000000006000000000000000000000000, .black, ⟨false, false, false, false⟩, none⟩, some ⟨48, 40, none⟩),
  (⟨0xc000000010000000000000060000000000000000000000000, .black, ⟨false, false, false, false⟩, none⟩, some ⟨48, 40, none⟩),
  (⟨0xc000000010000000000000600000000000000000000000000, .black, ⟨false, false, false, false⟩, none⟩, some ⟨48, 40, none⟩),
  (⟨0xc000000010000000000006000000000000000000000000000, .black, ⟨false, false, false, false⟩, none⟩, some ⟨48, 40, none⟩),
  (⟨0xc000000010000000000060000000000000000000000000000, .black, ⟨false, false, false, false⟩, none⟩, some ⟨48, 40, none⟩),
  (⟨0xc000000010000000000600000000000000000000000000000, .black, ⟨false, false, false, false⟩, none⟩, some ⟨48, 40, none⟩),
  (⟨0xc000000010000000600000000000000000000000000000000, .black, ⟨false, false, false, false⟩, none⟩, some ⟨48, 57, none⟩),
  (⟨0xc000000010000006000000000000000000000000000000000, .black, ⟨false, false, false, false⟩, none⟩, some ⟨48, 57, none⟩),
  (⟨0xc000000010000060000000000000000000000000000000000, .black, ⟨false, false, false, false⟩, none⟩, some ⟨48, 40, none⟩),
  (⟨0xc000000010000600000000000000000000000000000000000, .black, ⟨false, false, false, false⟩, none⟩, some ⟨48, 40, none⟩),
  (⟨0xc000000010006000000000000000000000000000000000000, .black, ⟨false, false, false, false⟩, none⟩, some ⟨48, 40, none⟩),
  (⟨0xc000000010060000000000000000000000000000000000000, .black, ⟨false, false, false, false⟩, none⟩, some ⟨48, 40, none⟩),
  (⟨0xc000006010000000000000000000000000000000000000000, .black, ⟨false, false, false, false⟩, none⟩, some ⟨48, 40, none⟩),
  (⟨0xc000060010000000000000000000000000000000000000000, .black, ⟨false, false, false, false⟩, none⟩, some ⟨48, 40, none⟩),
  (⟨0xc000600010000000000000000000000000000000000000000, .black, ⟨false, false, false, false⟩, none⟩, some ⟨48, 40, none⟩),
  (⟨0xc006000010000000000000000000000000000000000000000, .black, ⟨false, false, false, false⟩, none⟩, some ⟨48, 40, none⟩),
  (⟨0x60c000000010000000000000000000000000000000000000000, .black, ⟨false, false, false, false⟩, none⟩, some ⟨48, 40, none⟩),
  (⟨0x600c000000010000000000000000000000000000000000000000, .black, ⟨false, false, false, false⟩, none⟩, some ⟨48, 40, none⟩),
  (⟨0x6000c000000010000000000000000000000000000000000000000, .black, ⟨false, false, false, false⟩, none⟩, some ⟨48, 40, none⟩),
  (⟨0x60000c000000010000000000000000000000000000000000000000, .black, ⟨false, false, false, false⟩, none⟩, some ⟨48, 40, none⟩),
  (⟨0x6000000000c000000010000000000000000000000000000000000000000, .black, ⟨false, false, false, false⟩, none⟩, some ⟨48, 40, none⟩),
  (⟨0x60000000000c000000010000000000000000000000000000000000000000, .black, ⟨false, false, false, false⟩, none⟩, some ⟨48, 40, none⟩),
  (⟨0x600000000000c000000010000000000000000000000000000000000000000, .black, ⟨false, false, false, false⟩, none⟩, some ⟨48, 40, none⟩),
  (⟨0x6000000000000c000000010000000000000000000000000000000000000000, .black, ⟨false, false, false, false⟩, none⟩, some ⟨48, 40, none⟩),
  (⟨0xc00000000000000010000000600000000000000000000000000000000, .black, ⟨false, false, false, false⟩, none⟩, some ⟨56, 48, none⟩),
  (⟨0xc00000000000000010000006000000000000000000000000000000000, .black, ⟨false, false, false, false⟩, none⟩, some ⟨56, 48, none⟩),
  (⟨0xc00000000000000010000060000000000000000000000000000000000, .black, ⟨false, false, false, false⟩, none⟩, some ⟨56, 48, none⟩),
  (⟨0xc00000001000000600000000000000000000000000000000000000000, .black, ⟨false, false, false, false⟩, none⟩, none),
  (⟨0xc00000000000006010000000000000000000000000000000000000000, .black, ⟨false, false, false, false⟩, none⟩, some ⟨56, 48, none⟩),
  (⟨0xc00000600000000010000000000000000000000000000000000000000, .black, ⟨false, false, false, false⟩, none⟩, some ⟨56, 48, none⟩),
  (⟨0xc000000000000000010000000000000006000000000000000000000000, .black, ⟨false, false, false, false⟩, none⟩, some ⟨57, 48, none⟩),
  (⟨0xc000000000000000010000000000000060000000000000000000000000, .black, ⟨false, false, false, false⟩, none⟩, some ⟨57, 48, none⟩),
  (⟨0xc000000000000000010000000000000600000000000000000000000000, .black, ⟨false, false, false, false⟩, none⟩, some ⟨57, 48, none⟩),
  (⟨0xc000000000000000010000000600000000000000000000000000000000, .black, ⟨false, false, false, false⟩, none⟩, some ⟨57, 48, none⟩),
  (⟨0xc000000001000000000000000600000000000000000000000000000000, .black, ⟨false, false, false, false⟩, none⟩, some ⟨57, 48, none⟩),
  (⟨0xc000000000000000010000006000000000000000000000000000000000, .black, ⟨false, false, false, false⟩, none⟩, some ⟨57, 48, none⟩),
  (⟨0xc000000001000000000000006000000000000000000000000000000000, .black, ⟨false, false, false, false⟩, none⟩, some ⟨57, 48, none⟩),
  (⟨0xc000000000000000010000060000000000000000000000000000000000, .black, ⟨false, false, false, false⟩, none⟩, some ⟨57, 48, none⟩),
  (⟨0xc000000000000000010000600000000000000000000000000000000000, .black, ⟨false, false, false, false⟩, none⟩, some ⟨57, 48, none⟩),
  (⟨0xc000000000000000010006000000000000000000000000000000000000, .black, ⟨false, false, false, false⟩, none⟩, some ⟨57, 48, none⟩),
  (⟨0xc000000000000000610000000000000000000000000000000000000000, .black, ⟨false, false, false, false⟩, none⟩, some ⟨57, 56, none⟩),
  (⟨0xc000000000000006010000000000000000000000000000000000000000, .black, ⟨false, false, false, false⟩, none⟩, some ⟨57, 48, none⟩),
  (⟨0xc000000001000060000000000000000000000000000000000000000000, .black, ⟨false, false, false, false⟩, none⟩, some ⟨57, 48, none⟩),
  (⟨0xc000000000000600010000000000000000000000000000000000000000, .black, ⟨false, false, false, false⟩, none⟩, some ⟨57, 48, none⟩),
  (⟨0xc000006000000000010000000000000000000000000000000000000000, .black, ⟨false, false, false, false⟩, none⟩, some ⟨57, 48, none⟩),
  (⟨0xc000060000000000010000000000000000000000000000000000000000, .black, ⟨false, false, false, false⟩, none⟩, some ⟨57, 48, none⟩)]

def bareCheck (p : Position) : Bool :=
  (allSq.all fun s => match p.board s with
    | some ⟨.white, .king⟩ => true | some ⟨.white, _⟩ => false | _ => true) &&
  !p.castling.wk && !p.castling.wq && p.turn == .white

theorem bareCheck_spec {p} (h : bareCheck p = true) : Bare .white p := by
  simp only [bareCheck, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨fun s k hs => ?_, ⟨h2, h3⟩, fun ht => ?_⟩
  · have := h1 s (List.mem_finRange _)
    rw [hs] at this
    cases k <;> first | rfl | (simp at this)
  · rw [h4] at ht; cases ht

def Hold (p : Position) : Prop :=
  (∃ r ∈ tableW, p = r.pos) ∨ (∃ x ∈ tableB, p = x.1.pos) ∨ Bare .white p

def okW (r : Raw) : Bool := r.turn == .white &&
  allLegal r.pos fun m => tableB.any fun x => same (apply r.pos m) x.1

def okB (x : Raw × Option Move) : Bool := x.1.turn == .black &&
  match x.2 with
  | some m => legal x.1.pos m &&
      (bareCheck (apply x.1.pos m) || tableW.any fun r => same (apply x.1.pos m) r)
  | none => kingSafe x.1.pos.board .black && allLegal x.1.pos fun _ => false

theorem tableW_ok : tableW.all okW = true := by decide +kernel
theorem tableB_ok : tableB.all okB = true := by decide +kernel

theorem hold_safe : SafeSet .black Hold where
  notMated p hp ht hm := by
    rcases hp with ⟨r, hr, rfl⟩ | ⟨x, hx, rfl⟩ | hb
    · have := List.all_eq_true.1 tableW_ok r hr
      simp only [okW, Bool.and_eq_true, beq_iff_eq] at this
      rw [show r.pos.turn = r.turn from rfl, this.1] at ht; cases ht
    · have := List.all_eq_true.1 tableB_ok x hx
      simp only [okB, Bool.and_eq_true, beq_iff_eq] at this
      obtain ⟨r, o⟩ := x
      cases o with
      | some m => have h := (Bool.and_eq_true _ _ ▸ this.2).1; rw [hm.1 m] at h; cases h
      | none =>
        have h := (Bool.and_eq_true _ _ ▸ this.2).1
        have h2 := hm.2; rw [ht] at h2; simp only at h h2; rw [h] at h2; cases h2
    · exact (bare_safe .white).notMated p hb ht hm
  own p hp ht he := by
    rcases hp with ⟨r, hr, rfl⟩ | ⟨x, hx, rfl⟩ | hb
    · have := List.all_eq_true.1 tableW_ok r hr
      simp only [okW, Bool.and_eq_true, beq_iff_eq] at this
      rw [show r.pos.turn = r.turn from rfl, this.1] at ht; cases ht
    · have := List.all_eq_true.1 tableB_ok x hx
      simp only [okB, Bool.and_eq_true, beq_iff_eq] at this
      obtain ⟨r, o⟩ := x
      cases o with
      | some m =>
        obtain ⟨h1, h2⟩ := Bool.and_eq_true _ _ ▸ this.2
        refine ⟨m, h1, ?_⟩
        rcases Bool.or_eq_true _ _ ▸ h2 with h2 | h2
        · exact .inr (.inr (bareCheck_spec h2))
        · obtain ⟨r', hr', hs⟩ := List.any_eq_true.1 h2
          exact .inl ⟨r', hr', same_eq hs⟩
      | none =>
        obtain ⟨m, hl⟩ := he
        have := allLegal_spec (Bool.and_eq_true _ _ ▸ this.2).2 m hl; cases this
    · obtain ⟨m, hl, h⟩ := (bare_safe .white).own p hb ht he
      exact ⟨m, hl, .inr (.inr h)⟩
  other p hp ht m hl := by
    rcases hp with ⟨r, hr, rfl⟩ | ⟨x, hx, rfl⟩ | hb
    · have := List.all_eq_true.1 tableW_ok r hr
      simp only [okW, Bool.and_eq_true] at this
      obtain ⟨x, hx, hs⟩ := List.any_eq_true.1 (allLegal_spec this.2 m hl)
      exact .inr (.inl ⟨x, hx, same_eq hs⟩)
    · have := List.all_eq_true.1 tableB_ok x hx
      simp only [okB, Bool.and_eq_true, beq_iff_eq] at this
      rw [show x.1.pos.turn = x.1.turn from rfl, this.1] at ht; cases ht
    · exact .inr (.inr ((bare_safe .white).other p hb ht m hl))

/-- White: Kd6, pawn a6. Black: Kb8. White to move. -/
def cornerDraw : Raw := ⟨0xc000000000000060010000000000000000000000000000000000000000, .white, ⟨false, false, false, false⟩, none⟩

/-- **The position is a draw:** neither side can force mate. -/
theorem corner_draw : ¬ Wins .white cornerDraw.pos ∧ ¬ Wins .black cornerDraw.pos := by
  constructor
  · have h : tableW.any (fun r => same cornerDraw.pos r) = true := by decide +kernel
    obtain ⟨r, hr, hs⟩ := List.any_eq_true.1 h
    exact fun hw => (hold_safe.not_wins (p := cornerDraw.pos)) hw (.inl ⟨r, hr, same_eq hs⟩)
  · refine Bare.not_wins ⟨?_, ⟨rfl, rfl⟩, fun _ => by decide +kernel⟩
    have h : (allSq.all fun s => match cornerDraw.pos.board s with
      | some ⟨.black, .king⟩ => true | some ⟨.black, _⟩ => false | _ => true) = true := by decide +kernel
    intro s k hs
    have := List.all_eq_true.1 h s (List.mem_finRange _)
    rw [hs] at this
    cases k <;> first | rfl | (simp at this)

/-- Play a list of moves; `none` if one of them is not legal. -/
def play (p : Position) : List Move → Option Position
  | [] => some p
  | m :: l => if legal p m then play (apply p m) l else none

/-- The position is not dead: with help from Black, White can still give mate. -/
theorem mate_possible : ((play cornerDraw.pos [⟨40, 48, none⟩, ⟨57, 58, none⟩, ⟨48, 56, some .queen⟩]).any
    fun p => !kingSafe p.board p.turn && allLegal p fun _ => false) = true := by decide +kernel

end Chess
