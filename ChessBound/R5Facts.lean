import ChessBound.R5Hits
/-!
# Facts about the shape of a board
-/

namespace Chess.R5
open Count

/-- `D` (Black, to move) is not in check from two near men. -/
def NearB (b : Board) : Prop := NearCheck ⟨b, .black, ⟨false, false, false, false⟩, none⟩

/-- The boards to be counted, in normal form: White has just moved. -/
structure Nrm (b : Board) : Prop where
  inv : BoardInv b
  safe : kingSafe b .white = true
  near : NearB b
  kcond : men b + kA5.val (column b) ≤ 32

/-- The squares of the kings. -/
structure Kg (b : Board) (F R df dr : Nat) : Prop where
  hF : F < 8
  hR : R < 8
  hdf : df < 8
  hdr : dr < 8
  wk : b (qs F R) = some ⟨.white, .king⟩
  bk : b (qs df dr) = some ⟨.black, .king⟩

/-! ## Sums over squares -/

theorem sqs_qs : sqs = (List.range 8).flatMap fun f => (List.range 8).map (qs f) := by decide

theorem S_sqs (g : Sq → Nat) : S sqs g = S (List.range 8) fun f => S (List.range 8) fun r => g (qs f r) := by
  rw [sqs_qs, S_flatMap]
  apply S_congr; intro f _; rw [S_map]

/-- Squares of the officers. -/
def opos (u : Nat → Nat → Sh) : List (Nat × Nat) :=
  (List.range 8).flatMap fun f => (List.range 8).filterMap fun r => if u f r = .m then some (f, r) else none

theorem mem_opos {u : Nat → Nat → Sh} {p : Nat × Nat} (h : p ∈ opos u) : p.1 < 8 ∧ p.2 < 8 ∧ u p.1 p.2 = .m := by
  unfold opos at h
  simp only [List.mem_flatMap, List.mem_filterMap, List.mem_range] at h
  obtain ⟨f, hf, r, hr, h⟩ := h
  split at h
  · rename_i hu; cases h; exact ⟨hf, hr, hu⟩
  · cases h

theorem S_filterMap {α β : Type} (l : List α) (g : α → Option β) (w : β → Nat) :
    S (l.filterMap g) w = S l fun a => match g a with | some b => w b | none => 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.filterMap_cons, S_cons, ← ih]
    cases g a <;> simp

theorem S_opos (u : Nat → Nat → Sh) (w : Nat × Nat → Nat) : S (opos u) w =
    S (List.range 8) fun f => S (List.range 8) fun r => if u f r = .m then w (f, r) else 0 := by
  unfold opos
  rw [S_flatMap]
  apply S_congr; intro f _
  rw [S_filterMap]
  apply S_congr; intro r _
  by_cases h : u f r = .m <;> simp [h]

theorem opos_nodup (u : Nat → Nat → Sh) : (opos u).Nodup := by
  have h1 : (opos u).Sublist ((List.range 8).flatMap fun f => (List.range 8).map fun r => (f, r)) := by
    unfold opos
    have : ∀ l : List Nat, (l.flatMap fun f => (List.range 8).filterMap fun r => if u f r = .m then some (f, r) else none).Sublist
        (l.flatMap fun f => (List.range 8).map fun r => (f, r)) := by
      intro l
      induction l with
      | nil => exact .slnil
      | cons f l ih =>
        rw [List.flatMap_cons, List.flatMap_cons]
        refine List.Sublist.append ?_ ih
        generalize List.range 8 = m
        induction m with
        | nil => exact .slnil
        | cons r m ih =>
          rw [List.filterMap_cons, List.map_cons]
          split
          · exact ih.cons _
          · rename_i h; split at h
            · cases h; exact ih.cons_cons _
            · cases h
    exact this _
  exact h1.nodup (by decide)

theorem length_opos (u : Nat → Nat → Sh) : (opos u).length = offs u 8 := by
  have : (opos u).length = S (opos u) fun _ => 1 := by rw [S_const, Nat.mul_one]
  rw [this, S_opos]; rfl

/-! ## Pieces on the squares of the officers -/

/-- The man on a square. -/
def pcAt (b : Board) (p : Nat × Nat) : Piece := (b (qs p.1 p.2)).getD ⟨.white, .pawn⟩

def offK : Kind → Bool | .pawn => false | .king => false | _ => true

theorem shOf_off {c : Color} {q : Piece} (h : offK q.kind = true) : shOf .white (some q) = .m ∧ c = c := by
  obtain ⟨d, k⟩ := q
  cases d <;> cases k <;> simp [offK] at h <;> simp [shOf]

theorem pcAt_mem {b : Board} {p : Nat × Nat} (h : ub b p.1 p.2 = .m) :
    b (qs p.1 p.2) = some (pcAt b p) ∧ pcAt b p ∈ Lt := by
  unfold ub at h; unfold pcAt
  rcases hb : b (qs p.1 p.2) with _ | ⟨d, k⟩
  · rw [hb] at h; cases h
  · rw [hb] at h
    refine ⟨rfl, ?_⟩
    cases d <;> cases k <;> simp [shOf] at h <;> decide

/-- Counting men of an officer's kind on the squares of the officers. -/
theorem cnt_off (b : Board) (q : Piece) (hq : offK q.kind = true) (e : Nat → Nat → Bool) :
    S (List.range 8) (fun f => S (List.range 8) fun r => if (b (qs f r) == some q && e f r) = true then 1 else 0) =
      (opos (ub b)).countP fun p => decide (pcAt b p = q) && e p.1 p.2 := by
  rw [countP_eq_S, S_opos]
  apply S_congr; intro f _; apply S_congr; intro r _
  by_cases h : ub b f r = .m
  · have := (pcAt_mem (p := (f, r)) h).1
    simp only at this
    rw [ite_eq_left h, this]
    by_cases h2 : pcAt b (f, r) = q <;> simp [h2]
  · rw [ite_eq_right h]
    have : b (qs f r) ≠ some q := by
      intro h2; apply h; unfold ub; rw [h2]; exact (shOf_off (c := .white) hq).1
    simp [this]

theorem num_off (b : Board) (c : Color) (k : Kind) (hk : offK k = true) :
    num b c k = (opos (ub b)).countP fun p => decide (pcAt b p = ⟨c, k⟩) := by
  unfold num; rw [cnt_sq, S_sqs]
  have := cnt_off b ⟨c, k⟩ hk fun _ _ => true
  simpa using this

theorem bish_off (b : Board) (c : Color) (dk : Bool) :
    bishopsOn b c dk = (opos (ub b)).countP fun p => decide (pcAt b p = ⟨c, .bishop⟩) &&
      (((p.1 + p.2) % 2 == 0) == dk) := by
  unfold bishopsOn; rw [cnt_sq, S_sqs]
  rw [← cnt_off b ⟨c, .bishop⟩ rfl fun f r => ((f + r) % 2 == 0) == dk]
  apply S_congr; intro f hf; apply S_congr; intro r hr
  have hf := List.mem_range.1 hf; have hr := List.mem_range.1 hr
  have : isDark (qs f r) = ((f + r) % 2 == 0) := by
    simp only [isDark, file, rank, qs]; congr 1; omega
  rw [this]

/-! ## Pawns -/

theorem num_sum (b : Board) (c : Color) (k : Kind) : num b c k =
    S (List.range 8) fun f => S (List.range 8) fun r => if b (qs f r) = some ⟨c, k⟩ then 1 else 0 := by
  unfold num; rw [cnt_sq, S_sqs]
  apply S_congr; intro f _; apply S_congr; intro r _; simp

theorem pawn_sum (b : Board) (c : Color) (y : Sh) (hy : y = match c with | .white => .w | .black => .b) :
    num b c .pawn = S (List.range 8) fun f => S (List.range 8) fun r => if ub b f r = y then 1 else 0 := by
  rw [num_sum]
  apply S_congr; intro f _; apply S_congr; intro r _
  subst hy
  have : (b (qs f r) = some ⟨c, .pawn⟩) ↔ ub b f r = match c with | .white => .w | .black => .b := by
    unfold ub
    cases c with
    | white => exact ⟨fun h => by rw [h]; rfl, shOf_w⟩
    | black => exact ⟨fun h => by rw [h]; rfl, shOf_b⟩
  simp only [this]

theorem wd_cons (y : Sh) (l : List Sh) : wd (y :: l) =
    (match y with | .w => [true] | .b => [false] | _ => []) ++ wd l := by
  cases y <;> rfl

theorem wd_count (l : List Sh) : (wd l).countP (· = true) = S l (fun y => if y = .w then 1 else 0) ∧
    (wd l).countP (· = false) = S l (fun y => if y = .b then 1 else 0) := by
  induction l with
  | nil => exact ⟨rfl, rfl⟩
  | cons y l ih =>
    rw [wd_cons, S_cons, S_cons, ← ih.1, ← ih.2]
    cases y <;> simp [Nat.add_comm]

theorem pst_a (u : Nat → Nat → Sh) (f : Nat) : (pst u f).a =
    S (List.range f) fun g => S (List.range 8) fun r => if u g r = .w then 1 else 0 := by
  induction f with
  | zero => rfl
  | succ f ih =>
    rw [S_range_succ, ← ih]
    show (pst u f).a + (wd (colOf u f)).countP (· = true) = _
    rw [(wd_count _).1]; unfold colOf; rw [S_map]

theorem pst_b (u : Nat → Nat → Sh) (f : Nat) : (pst u f).b =
    S (List.range f) fun g => S (List.range 8) fun r => if u g r = .b then 1 else 0 := by
  induction f with
  | zero => rfl
  | succ f ih =>
    rw [S_range_succ, ← ih]
    show (pst u f).b + (wd (colOf u f)).countP (· = false) = _
    rw [(wd_count _).2]; unfold colOf; rw [S_map]

theorem fold_match (l : List (Option Piece)) (st : Nat × Nat) :
    l.foldl faceStep st = (wd (l.map (shOf .white))).foldl mstep st := by
  induction l generalizing st with
  | nil => rfl
  | cons v l ih =>
    rw [List.foldl_cons, List.map_cons, wd_cons, List.foldl_append, ih]
    congr 1
    obtain ⟨w, m⟩ := st
    rcases v with _ | ⟨d, k⟩
    · cases w <;> rfl
    · cases w <;> cases d <;> cases k <;> rfl

theorem col_cells (b : Board) (f : Nat) (hf : f < 8) :
    colOf (ub b) f = (fileCells b ⟨f, hf⟩).map (shOf .white) := by
  unfold colOf fileCells
  rw [List.map_map]
  have : (List.range 8) = (List.finRange 8).map fun r => r.val := by decide
  rw [this, List.map_map]
  apply List.map_congr_left
  intro r _
  simp only [Function.comp, ub]
  congr 2
  apply Fin.ext; simp only [qs]; omega

theorem pst_f (b : Board) (f : Nat) (hf : f ≤ 8) : (pst (ub b) f).f =
    S (List.range f) fun g => if h : g < 8 then facingOn b ⟨g, h⟩ else 0 := by
  induction f with
  | zero => rfl
  | succ f ih =>
    rw [S_range_succ, ← ih (by omega)]
    show (pst (ub b) f).f + ((wd (colOf (ub b) f)).foldl mstep (0, 0)).2 = _
    rw [dite_eq_left_of_eq_true (eq_true (by omega : f < 8))]
    rw [col_cells b f (by omega), ← fold_match]; rfl

theorem facing_sum (b : Board) : facing b = (pst (ub b) 8).f := by
  rw [pst_f b 8 (Nat.le_refl _)]
  unfold facing
  rw [sum_eq_S]
  have : (List.range 8) = (List.finRange 8).map fun r => r.val := by decide
  rw [this, S_map]
  apply S_congr; intro g _
  rw [dite_eq_left_of_eq_true (eq_true g.isLt)]

theorem wd_column (b : Board) (f : Nat) (hf : f < 8) : (wd (colOf (ub b) f)).map bc = column b ⟨f, hf⟩ := by
  rw [col_cells b f hf]
  unfold column
  generalize fileCells b ⟨f, hf⟩ = l
  induction l with
  | nil => rfl
  | cons v l ih =>
    rw [List.map_cons, wd_cons, List.map_append, ih, List.filterMap_cons]
    rcases v with _ | ⟨d, k⟩
    · rfl
    · cases d <;> cases k <;> rfl

theorem pst_q (b : Board) : (pst (ub b) 8).q = kA5.val (column b) := by
  have h : ∀ f (hf : f < 8), (pst (ub b) (f + 1)).q =
      kA5.step f (pst (ub b) f).q (ccls (wcode (column b ⟨f, hf⟩))) := by
    intro f hf; rw [← wd_column b f hf]; rfl
  unfold KAut.val
  rw [show (List.finRange 8) = [0, 1, 2, 3, 4, 5, 6, 7] from by decide]
  simp only [List.map_cons, List.map_nil, KAut.run]
  rw [h 7 (by decide), h 6 (by decide), h 5 (by decide), h 4 (by decide), h 3 (by decide), h 2 (by decide),
    h 1 (by decide), h 0 (by decide)]
  rfl

/-! ## Number of men -/

theorem king_sum {b : Board} (h : BoardInv b) (y : Sh) (hy : y = .o ∨ y = .x) :
    S (List.range 8) (fun f => S (List.range 8) fun r => if ub b f r = y then 1 else 0) = 1 := by
  have h1 : ∀ c : Color, num b c .king = 1 := fun c => by cases c; exact h.whiteKing; exact h.blackKing
  have h2 : ∀ (c : Color) (y : Sh), (∀ v, v = some ⟨c, .king⟩ ↔ shOf .white v = y) →
      S (List.range 8) (fun f => S (List.range 8) fun r => if ub b f r = y then 1 else 0) = 1 := by
    intro c y hv
    refine Eq.trans ?_ (h1 c)
    rw [num_sum]
    apply S_congr; intro f _; apply S_congr; intro r _
    by_cases hh : ub b f r = y
    · rw [ite_eq_left hh, ite_eq_left ((hv _).2 hh)]
    · rw [ite_eq_right hh, ite_eq_right fun h => hh ((hv _).1 h)]
  rcases hy with rfl | rfl
  · exact h2 .white .o fun v => ⟨fun h => by rw [h]; rfl, shOf_o⟩
  · exact h2 .black .x fun v => ⟨fun h => by rw [h]; rfl, shOf_x⟩

theorem men_sum {b : Board} (h : BoardInv b) :
    men b = 2 + (pst (ub b) 8).a + (pst (ub b) 8).b + offs (ub b) 8 := by
  have ho := king_sum h .o (.inl rfl)
  have hx := king_sum h .x (.inr rfl)
  rw [pst_a, pst_b]
  unfold offs men
  rw [cnt_sq, S_sqs]
  have : ∀ f r, (if (b (qs f r)).isSome = true then 1 else 0) =
      (if ub b f r = .o then 1 else 0) + (if ub b f r = .x then 1 else 0) + (if ub b f r = .w then 1 else 0) +
      (if ub b f r = .b then 1 else 0) + mm (ub b f r) := by
    intro f r
    unfold ub mm
    rcases b (qs f r) with _ | ⟨d, k⟩
    · rfl
    · cases d <;> cases k <;> rfl
  simp only [this, S_add]
  rw [ho, hx]

end Chess.R5
