import ChessBound.R5SpecialPack
import ChessBound.R5SpecialCastle
/-!
# Castling and en passant positions: the parts without numerical evaluation of the passes

`EpVals` lists bounds for the passes over the files; they are checked in `R5SpecialNum*.lean`.
-/

namespace Chess.Count

set_option maxRecDepth 100000
set_option Elab.async false

/-! ## En passant positions without castling rights -/

theorem letters (c : Color) : LetterBound c (ccOf ccT c) :=
  letterBound_of_chk matTab_ok (by decide +kernel) ccT let_all c

/-- Files a to d; the others follow by reflection. -/
def fsL : List (Fin 8) := [0, 1, 2, 3]

/-- `L` lists valid bounds for the ranks, one number for each of the files a to d. -/
def EpValsC (c : Color) (cc : Nat → Nat → Nat → Nat → Nat) (L : List (Nat × Nat × Nat × Nat)) : Prop :=
  ∀ r < 8, epOK c r [0] cc (L.getD r (0, 0, 0, 0)).1 = true ∧
    epOK c r [1] cc (L.getD r (0, 0, 0, 0)).2.1 = true ∧
    epOK c r [2] cc (L.getD r (0, 0, 0, 0)).2.2.1 = true ∧
    epOK c r [3] cc (L.getD r (0, 0, 0, 0)).2.2.2 = true

/-- Sum of the four numbers. -/
def sum4 (v : Nat × Nat × Nat × Nat) : Nat := v.1 + (v.2.1 + (v.2.2.1 + v.2.2.2))

def EpVals (c : Color) (L : List (Nat × Nat × Nat × Nat)) : Prop := EpValsC c (ccOf ccT c) L

/-- Boards with an en passant pattern after a move by `c`. -/
def EpB (c : Color) (x : Fin 8 × Bool) (b : Board) : Prop :=
  BoardInv b ∧ kingSafe b c = true ∧ ∀ g, okM (epAl c (epTy x g)) (colB c b g)

theorem king_somewhere {b : Board} {c : Color} (hI : BoardInv b) (hs : kingSafe b c = true) :
    ∃ r f : Fin 8, KB b c f r := by
  have hk := numK hI c
  have : ∃ s, b s = some ⟨c, .king⟩ := by
    apply Classical.byContradiction
    intro hn
    have h0 : num b c .king = 0 := by
      rw [num_eq]; apply S_eq_zero; intro s _
      exact ite_eq_right fun e => hn ⟨s, e⟩
    omega
  obtain ⟨s, hs'⟩ := this
  have hsq : ∃ f r : Fin 8, s = sqN f r.val := by
    refine ⟨⟨s.val % 8, by omega⟩, ⟨s.val / 8, by omega⟩, ?_⟩
    apply Fin.ext; simp only [sqN]; omega
  obtain ⟨f, r, rfl⟩ := hsq
  exact ⟨r, f, hI, hs', unatt_of_safe hs hs'⟩

theorem S_mul_comm3 {α β γ : Type} (X : List α) (R : List β) (F : List γ) (f : α → β → γ → Nat) :
    S X (fun x => S R fun r => S F fun g => f x r g) = S R fun r => S F fun g => S X fun x => f x r g := by
  rw [S_comm]
  apply S_congr; intro r _
  rw [S_comm]

/-- All patterns and all squares of the king. -/
theorem epB_cardC (c : Color) (cc : Nat → Nat → Nat → Nat → Nat) (hcc : LetterBound c cc)
    (hz : ∀ k w b m, 30 < k ∨ 8 < w ∨ 8 < b ∨ 8 < m → cc k w b m = 0)
    (L : List (Nat × Nat × Nat × Nat)) (hL : EpValsC c cc L) :
    ∃ N : Fin 8 × Bool → Nat, (∀ x, CardLE (EpB c x) (N x)) ∧
      2 ^ 40 * S epCases N ≤ S (List.range 8) fun r => 2 * sum4 (L.getD r (0, 0, 0, 0)) := by
  have h0 := fun (x : Fin 8 × Bool) f r => king_cardM c cc hcc f r (fun g => epAl c (epTy x g))
  have h1 : ∃ N : Fin 8 × Bool → Fin 8 → Fin 8 → Nat, ∀ x f r,
      2 ^ 40 * N x f r ≤ endL r.val (7 - f.val) * endL r.val f.val *
        ev (totM c r.val f fun g => epAl c (epTy x g)) (cS cc) ∧
      CardLE (fun b : Board => KB b c f r ∧ ∀ g, okM (epAl c (epTy x g)) (colB c b g)) (N x f r) :=
    ⟨fun x f r => (h0 x f r).choose, fun x f r => (h0 x f r).choose_spec⟩
  obtain ⟨N, h⟩ := h1
  refine ⟨fun x => S (List.finRange 8) fun r => S (List.finRange 8) fun f => N x f r, ?_, ?_⟩
  · intro x
    have h1 := CardLE.exists_mem (List.finRange 8) _ fun r _ =>
      CardLE.exists_mem (List.finRange 8) _ fun f _ => (h x f r).2
    refine h1.mono ?_ (Nat.le_refl _)
    rintro b ⟨hI, hs, hm⟩
    obtain ⟨r, f, hk⟩ := king_somewhere hI hs
    exact ⟨r, by simp, f, by simp, hk, hm⟩
  · rw [S_mul_comm3, ← S_mul_left]
    have e : S (List.range 8) (fun r => 2 * sum4 (L.getD r (0, 0, 0, 0))) =
        S (List.finRange 8) (fun r => 2 * sum4 (L.getD r.val (0, 0, 0, 0))) := by
      have : List.range 8 = (List.finRange 8).map Fin.val := by decide
      rw [this, S_map]
    rw [e]
    apply S_mono; intro r _
    have h1 : ev (epF c r.val fsL) (cS cc) ≤ sum4 (L.getD r.val (0, 0, 0, 0)) := by
      have e0 : epF c r.val fsL = epF c r.val [0] ++ (epF c r.val [1] ++
          (epF c r.val [2] ++ epF c r.val [3])) := by
        unfold epF
        rw [← List.flatMap_append, ← List.flatMap_append, ← List.flatMap_append]; rfl
      obtain ⟨h1, h2, h3, h4⟩ := hL r.val r.isLt
      rw [e0, ev_append, ev_append, ev_append]
      exact Nat.add_le_add (ep_le c r.val [0] _ _ hz h1) (Nat.add_le_add (ep_le c r.val [1] _ _ hz h2)
        (Nat.add_le_add (ep_le c r.val [2] _ _ hz h3) (ep_le c r.val [3] _ _ hz h4)))
    refine Nat.le_trans ?_ (Nat.mul_le_mul_left 2 h1)
    have hr : ev (epF c r.val (fsL.map Fin.rev)) (cS cc) = ev (epF c r.val fsL) (cS cc) := by
      unfold epF
      rw [ev_flatMap, ev_flatMap, S_map]
      apply S_congr; intro f _
      rw [ev_scale, ev_scale, E2_rev c r.val f (epAl c)]
      refine congrArg (· * _) ?_
      have e1 : 7 - f.rev.val = f.val := by rw [Fin.val_rev]; omega
      have e2 : f.rev.val = 7 - f.val := by rw [Fin.val_rev]; omega
      rw [e1, e2, Nat.mul_comm]
    rw [Nat.two_mul]
    refine Nat.le_trans ?_ (Nat.add_le_add_left (Nat.le_of_eq hr) _)
    have e2 : ∀ fs, ev (epF c r.val fs) (cS cc) = S fs fun f =>
        endL r.val (7 - f.val) * endL r.val f.val * S epCases fun x =>
          ev (totM c r.val f (fun g => epAl c (epTy x g))) (cS cc) := by
      intro fs
      unfold epF
      rw [ev_flatMap]
      apply S_congr; intro f _
      rw [ev_scale, ← patterns_sum]
      refine congrArg (endL r.val (7 - f.val) * endL r.val f.val * ·) ?_
      apply S_congr; intro x _
      exact (totM_prod c r.val f (fun g => epAl c (epTy x g)) (cS cc)).symm
    have hp : (fsL ++ fsL.map Fin.rev).Perm (List.finRange 8) := by decide
    rw [e2, e2, ← S_append, S_perm hp, ← S_mul_left]
    apply S_mono; intro f _
    rw [← S_mul_left, ← S_mul_left]
    apply S_mono; intro x _
    exact (h x f r).1

theorem epB_card (c : Color) (L : List (Nat × Nat × Nat × Nat)) (hL : EpVals c L) :
    ∃ N : Fin 8 × Bool → Nat, (∀ x, CardLE (EpB c x) (N x)) ∧
      2 ^ 40 * S epCases N ≤ S (List.range 8) fun r => 2 * sum4 (L.getD r (0, 0, 0, 0)) :=
  epB_cardC c (ccOf ccT c) (letters c) (ccOf_zero (t := ccT) (by decide +kernel) c) L hL

def noCas : Castling := ⟨false, false, false, false⟩

/-- Positions after a double step of `c`, without castling rights. -/
def EpPos (c : Color) (p : Position) : Prop :=
  p.turn = c.opp ∧ p.castling = noCas ∧ ∃ x ∈ epCases, p.ep = some (epTarget c x.1) ∧ EpB c x p.board

theorem epPos_card (c : Color) (L : List (Nat × Nat × Nat × Nat)) (hL : EpVals c L) :
    CardLE (EpPos c)
      ((S (List.range 8) fun r => 2 * sum4 (L.getD r (0, 0, 0, 0))) / 2 ^ 40) := by
  obtain ⟨N, h1, h2⟩ := epB_card c L hL
  have h3 := CardLE.exists_mem (P := fun x (p : Position) => p.turn = c.opp ∧ p.castling = noCas ∧
    p.ep = some (epTarget c x.1) ∧ EpB c x p.board) epCases N (by
      intro x _
      obtain ⟨f, g1, g2⟩ := h1 x
      refine ⟨fun p => f p.board, fun p hp => g1 _ hp.2.2.2, fun p q hp hq hpq => ?_⟩
      have := g2 _ _ hp.2.2.2 hq.2.2.2 hpq
      obtain ⟨b, tu, r, e⟩ := p
      obtain ⟨b', tu', r', e'⟩ := q
      obtain ⟨p1, p2, p3, _⟩ := hp
      obtain ⟨q1, q2, q3, _⟩ := hq
      simp only at p1 p2 p3 q1 q2 q3 this
      subst p1 p2 p3 q1 q2 q3 this
      rfl)
  refine h3.mono ?_ ?_
  · rintro p ⟨a, b, x, hx, d, e⟩; exact ⟨x, hx, a, b, d, e⟩
  · rw [Nat.le_div_iff_mul_le (by decide), Nat.mul_comm]; exact h2

theorem ep_masks (c : Color) (x : Fin 8 × Bool) (hx : x ∈ epCases) (b : Board)
    (h1 : b (epHome c x.1) = none) (h2 : b (epTarget c x.1) = none)
    (h3 : b (epLand c x.1) = some ⟨c, .pawn⟩) (h4 : b (epSide c x.1 x.2) = some ⟨c.opp, .pawn⟩)
    (g : Fin 8) : okM (epAl c (epTy x g)) (colB c b g) := by
  have key : ∀ c : Color, ∀ x ∈ epCases, ∀ g y : Fin 8, ∀ a : Sh,
      epAl c (epTy x g) y.val a = true ∨
      ((sqN g y.val = epHome c x.1 ∨ sqN g y.val = epTarget c x.1) ∧ epAl c (epTy x g) y.val .e = true) ∨
      (sqN g y.val = epLand c x.1 ∧ epAl c (epTy x g) y.val (pE c.opp) = true) ∨
      (sqN g y.val = epSide c x.1 x.2 ∧ epAl c (epTy x g) y.val (pE c) = true) := by
    have : ∀ c ∈ [Color.white, .black], ∀ x ∈ epCases, ∀ g ∈ List.finRange 8, ∀ y ∈ List.finRange 8,
        ∀ a ∈ allSh, epAl c (epTy x g) y.val a = true ∨
      ((sqN g y.val = epHome c x.1 ∨ sqN g y.val = epTarget c x.1) ∧ epAl c (epTy x g) y.val .e = true) ∨
      (sqN g y.val = epLand c x.1 ∧ epAl c (epTy x g) y.val (pE c.opp) = true) ∨
      (sqN g y.val = epSide c x.1 x.2 ∧ epAl c (epTy x g) y.val (pE c) = true) := by decide +kernel
    intro c x hx g y a
    exact this c (by cases c <;> simp) x hx g (by simp) y (by simp) a (mem_allSh a)
  intro y a hya
  obtain ⟨hy, ha⟩ := colB_get' hya
  rcases key c x hx g ⟨y, hy⟩ a with h | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
  · exact h
  · have : b (sqN g y) = none := by
      rcases h with h | h
      · exact (congrArg b h).trans h1
      · exact (congrArg b h).trans h2
    rw [this] at ha; rw [ha]; exact h'
  · have : b (sqN g y) = some ⟨c, .pawn⟩ := (congrArg b h).trans h3
    rw [this] at ha; rw [ha]; cases c <;> exact h'
  · have : b (sqN g y) = some ⟨c.opp, .pawn⟩ := (congrArg b h).trans h4
    rw [this] at ha; rw [ha]; cases c <;> exact h'

theorem epPos_of_inv {p : Position} (h : Inv p) (hc : p.castling = noCas) (he : p.ep ≠ none) :
    EpPos p.turn.opp p := by
  obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.1 he
  obtain ⟨ht0, home, land, side, h1, h2, h3, h4, h5, h6, h7⟩ := h.ep t ht
  obtain ⟨x, hx, rfl, rfl, rfl, rfl⟩ := ep_geom _ home t land side h1 h2 h3 h6
  have ho : p.turn.opp.opp = p.turn := by cases p.turn <;> rfl
  refine ⟨ho.symm, hc, x, hx, ht, h.board, h.safe, ?_⟩
  exact ep_masks _ x hx _ h4 ht0 h5 (by rw [ho]; exact h7)

/-! ## The other special positions -/

/-- Bound for the cases other than en passant without rights; `0` for the cases counted
elsewhere. -/
def valS (x : Par) : Nat :=
  if x = plainPar ∨ x = (some .white, 2, 0, 1, 1) ∨ x = (some .black, 2, 0, 1, 1) then 0
  else if x = parOne .white false then oneN .white false
  else if x = parOne .white true then oneN .white true
  else if x = parOne .black false then oneN .black false
  else if x = parOne .black true then oneN .black true
  else parN x

/-- Data counted by `valS`. -/
def restQ (x : Par) : Bool :=
  !(decide (x = plainPar) || decide (x = (some .white, 2, 0, 1, 1)) ||
    decide (x = (some .black, 2, 0, 1, 1)))

theorem valS_card (k : Case) (hk : k ∈ cases) (hq : restQ k.par = true) :
    CardLE k.Has (valS k.par) := by
  unfold restQ at hq
  simp only [Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not] at hq
  unfold valS
  rw [ite_eq_right (fun h => h.elim hq.1.1 fun h => h.elim hq.1.2 hq.2)]
  split
  · rename_i h; exact one_card _ _ k hk h
  · split
    · rename_i h; exact one_card _ _ k hk h
    · split
      · rename_i h; exact one_card _ _ k hk h
      · split
        · rename_i h; exact one_card _ _ k hk h
        · exact case_card' k hk

theorem not_rest (k : Case) (hk : k ∈ cases) (h : restQ k.par = false) : k.cas = noCas := by
  have h1 : cases.all (fun k => restQ k.par || decide (k.cas = noCas)) = true := by decide +kernel
  have := List.all_eq_true.1 h1 k hk
  simpa [h] using this

/-- Value of the remaining cases. -/
def restN : Nat := S classes fun x => x.1 * valS x.2

/-- Special positions: a castling right or an en passant target. -/
def Special (p : Position) : Prop := p.castling ≠ noCas ∨ p.ep ≠ none

theorem rest_card : CardLE (fun p => ∃ k ∈ cases.filter fun k => restQ k.par, k.Has p) restN := by
  refine (CardLE.exists_mem _ (fun k => valS k.par) fun k hk =>
    valS_card k (List.mem_filter.1 hk).1 (List.mem_filter.1 hk).2).mono (fun _ h => h) ?_
  rw [S_filter]
  unfold restN
  rw [← S_cases' valS]
  apply S_mono; intro k _
  split
  · exact Nat.le_refl _
  · exact Nat.zero_le _

theorem special_split {p : Position} (h : Inv p) (hs : Special p) :
    (∃ k ∈ cases.filter fun k => restQ k.par, k.Has p) ∨ EpPos .white p ∨ EpPos .black p := by
  obtain ⟨k, hk, hh⟩ := inv_case h
  cases hq : restQ k.par with
  | true => exact Or.inl ⟨k, List.mem_filter.2 ⟨hk, hq⟩, hh⟩
  | false =>
    right
    have hc : p.castling = noCas := hh.2.1.trans (not_rest k hk hq)
    have := epPos_of_inv h hc (hs.resolve_left fun h => h hc)
    cases ht : p.turn with
    | white => rw [ht] at this; exact Or.inr this
    | black => rw [ht] at this; exact Or.inl this

end Chess.Count
