import ChessBound.E7Count
import ChessBound.R7Castle
import ChessBound.E7One
/-!
# Positions with an en passant target and no castling right

After a flip of the board white has made the double step, after a mirror image its file is even. Then the board shows one of the seven patterns of `codeE`.
-/

namespace Chess.R7.Ep
open Count R5 R6 DC

/-! ## Pairs of kings -/

/-- A pattern and a board that shows it, for one pair of kings. -/
def PosE (F R df dr : Nat) (x : Nat × Board) : Prop := x.1 < 7 ∧ PosC (codeE x.1) F R df dr x.2

theorem card_pats {A : Nat → Board → Prop} {n : Nat → Nat} (h : ∀ P < 7, CardLE (A P) (n P)) :
    CardLE (fun x : Nat × Board => x.1 < 7 ∧ A x.1 x.2) (S (List.range 7) n) := by
  refine (CardLE.exists_mem (List.range 7) n (P := fun P x => x.1 = P ∧ A P x.2) fun P hP => ?_).mono
    (fun x hx => ⟨x.1, List.mem_range.2 hx.1, rfl, hx.2⟩) (Nat.le_refl _)
  obtain ⟨f, f1, f2⟩ := h P (List.mem_range.1 hP)
  refine ⟨fun x => f x.2, fun x hx => f1 _ hx.2, fun x y hx hy hxy => ?_⟩
  obtain ⟨p, b⟩ := x
  obtain ⟨q, c⟩ := y
  obtain ⟨h1, h2⟩ := hx
  obtain ⟨h3, h4⟩ := hy
  simp only at h1 h2 h3 h4 hxy
  subst h1 h3
  rw [f2 _ _ h2 h4 hxy]

/-- Bounds for all squares of `D`'s king: entry `8 df + dr`. -/
def SqE (F R : Nat) (cs : List Nat) : Prop := ∀ df < 8, ∀ dr < 8, adjK F R df dr = true ∨ CardLE (PosE F R df dr) (cs.getD (8 * df + dr) 0)

def totalE (cs : Nat → Nat → List Nat) : Nat :=
  S (List.range 8) fun F => S (List.range 8) fun R => S (List.range 8) fun df => S (List.range 8) fun dr => (cs F R).getD (8 * df + dr) 0

/-- Boards with a pattern, any kings. -/
def BdE (x : Nat × Board) : Prop := x.1 < 7 ∧ Nrm x.2 ∧ One 1 .white x.2 ∧ ∀ f < 8, ∀ r < 8, fitE (codeE x.1 f r) (sw (ub x.2) f r)

theorem bdE_card {cs : Nat → Nat → List Nat} (h : ∀ F < 8, ∀ R < 8, SqE F R (cs F R)) : CardLE BdE (totalE cs) := by
  refine (CardLE.exists_mem (List.range 8) _ (P := fun F x => ∃ R ∈ List.range 8, ∃ df ∈ List.range 8, ∃ dr ∈ List.range 8, PosE F R df dr x) fun F hF =>
    CardLE.exists_mem (List.range 8) _ (P := fun R x => ∃ df ∈ List.range 8, ∃ dr ∈ List.range 8, PosE F R df dr x) fun R hR =>
    CardLE.exists_mem (List.range 8) _ (P := fun df x => ∃ dr ∈ List.range 8, PosE F R df dr x) fun df hdf =>
    CardLE.exists_mem (List.range 8) _ (P := fun dr x => PosE F R df dr x) fun dr hdr => ?_).mono ?_ (Nat.le_refl _)
  · rcases h F (List.mem_range.1 hF) R (List.mem_range.1 hR) df (List.mem_range.1 hdf) dr (List.mem_range.1 hdr) with h1 | h1
    · refine (CardLE.false fun x hx => ?_).mono (fun _ h => h) (Nat.zero_le _)
      rw [not_adj hx.2.1.1 hx.2.1.2.1] at h1; cases h1
    · exact h1
  · rintro x ⟨h0, hn, h1, h2⟩
    obtain ⟨F, hF, R, hR, hw⟩ := king_at hn.inv.whiteKing
    obtain ⟨df, hdf, dr, hdr, hk⟩ := king_at hn.inv.blackKing
    exact ⟨F, List.mem_range.2 hF, R, List.mem_range.2 hR, df, List.mem_range.2 hdf, dr, List.mem_range.2 hdr, h0, ⟨hn, ⟨hF, hR, hdf, hdr, hw, hk⟩, h1⟩, h2⟩

/-! ## The pattern of a position -/

theorem one_of {c : Color} {b : Board} (hk : ∃ k, b k = some ⟨c.opp, .king⟩) (h : Rul 1 c b) : One 1 c b := by
  rcases h with h | h
  · exact h
  · obtain ⟨k, hk⟩ := hk
    obtain ⟨q, hq, _⟩ := h k hk
    rw [pats1] at hq; cases hq

theorem geoW : ∀ home : Sq, rank home = 1 → ∃ f < 8, home = qs f 1 ∧ shift home (0, 1) = some (qs f 2) ∧ shift home (0, 2 * 1) = some (qs f 3) := by decide +kernel
theorem geoB : ∀ home : Sq, rank home = 6 → ∃ f < 8, home = qs f 6 ∧ shift home (0, -1) = some (qs f 5) ∧ shift home (0, 2 * -1) = some (qs f 4) := by decide +kernel
theorem sideW : ∀ f < 8, ∀ s : Sq, (shift (qs f 3) (1, 0) = some s ∨ shift (qs f 3) (-1, 0) = some s) → ∃ g < 8, s = qs g 3 ∧ (g = f + 1 ∨ f = g + 1) := by decide +kernel
theorem sideB' : ∀ f < 8, ∀ s : Sq, (shift (qs f 4) (1, 0) = some s ∨ shift (qs f 4) (-1, 0) = some s) → ∃ g < 8, s = qs g 4 ∧ (g = f + 1 ∨ f = g + 1) := by decide +kernel

/-- The target when it is the turn of `t`, white pawn on file `f` after the flip. -/
def tgt (t : Color) (f : Nat) : Sq := match t with | .black => qs f 2 | .white => qs f 5

/-- Contents of a board with a white pawn that has made a double step on file `f` and a black pawn beside it on file `g`. -/
structure Dbl (b : Board) (f g : Nat) : Prop where
  hf : f < 8
  hg : g < 8
  nb : g = f + 1 ∨ f = g + 1
  e1 : b (qs f 1) = none
  e2 : b (qs f 2) = none
  w : b (qs f 3) = some ⟨.white, .pawn⟩
  b' : b (qs g 3) = some ⟨.black, .pawn⟩

theorem dbl_of {p : Position} (h : EpInv p) (he : p.ep ≠ none) : ∃ f g, p.ep = some (tgt p.turn f) ∧ Dbl (sideB p.turn p.board) f g := by
  obtain ⟨b, tu, c, e⟩ := p
  cases e with
  | none => exact absurd rfl he
  | some e =>
    obtain ⟨h1, home, land, side, h2, h3, h4, h5, h6, h7, h8⟩ := h e rfl
    simp only at h1 h2 h3 h4 h5 h6 h7 h8 ⊢
    cases tu with
    | black =>
      obtain ⟨f, hf, a1, a2, a3⟩ := geoW home h2
      have b1 : shift home (0, 1) = some e := h3
      have b2 : shift home (0, 2 * 1) = some land := h4
      rw [a2] at b1; rw [a3] at b2
      cases b1; cases b2; subst a1
      obtain ⟨g, hg, a4, a5⟩ := sideW f hf side h7
      subst a4
      exact ⟨f, g, rfl, hf, hg, a5, h5, h1, h6, h8⟩
    | white =>
      obtain ⟨f, hf, a1, a2, a3⟩ := geoB home h2
      have b1 : shift home (0, -1) = some e := h3
      have b2 : shift home (0, 2 * -1) = some land := h4
      rw [a2] at b1; rw [a3] at b2
      cases b1; cases b2; subst a1
      obtain ⟨g, hg, a4, a5⟩ := sideB' f hf side h7
      subst a4
      have fl : ∀ f < 8, ∀ r < 8, flp.σ (qs f r) = qs f (7 - r) := by decide +kernel
      refine ⟨f, g, rfl, hf, hg, a5, ?_, ?_, ?_, ?_⟩
      · exact (act_none flp_ok).2 (by rw [fl f hf 1 (by decide)]; exact h5)
      · exact (act_none flp_ok).2 (by rw [fl f hf 2 (by decide)]; exact h1)
      · exact (act_some flp_ok).2 (by rw [fl f hf 3 (by decide)]; exact h6)
      · exact (act_some flp_ok).2 (by rw [fl g hg 3 (by decide)]; exact h8)

theorem Dbl.mir {b : Board} {f g : Nat} (h : Dbl b f g) : Dbl (R5.mir.act b) (7 - f) (7 - g) := by
  have ml : ∀ f < 8, ∀ r < 8, R5.mir.σ (qs (7 - f) r) = qs f r := by decide +kernel
  have := h.hf; have := h.hg; have := h.nb
  refine ⟨by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩
  · exact (act_none mir_ok).2 (by rw [ml f h.hf 1 (by decide)]; exact h.e1)
  · exact (act_none mir_ok).2 (by rw [ml f h.hf 2 (by decide)]; exact h.e2)
  · exact (act_some mir_ok).2 (by rw [ml f h.hf 3 (by decide)]; exact h.w)
  · exact (act_some mir_ok).2 (by rw [ml g h.hg 3 (by decide)]; exact h.b')

/-- File of the white pawn of a pattern. -/
def pfE (P : Nat) : Nat := if P % 2 = 0 then P else P + 1

theorem Dbl.fit {b : Board} {f g : Nat} (h : Dbl b f g) (hf : f % 2 = 0) :
    ∃ P < 7, pfE P = f ∧ ∀ i < 8, ∀ r < 8, fitE (codeE P i r) (sw (ub b) i r) := by
  have h1 := h.hf; have h2 := h.hg
  have key : ∀ i r, (i = f ∨ i = g) → fitE (codeF i r) (sw (ub b) i r) := by
    intro i r hi
    unfold codeF
    by_cases hr : r = 3
    · rw [ite_eq_left hr]; subst hr
      show sw (ub b) i 3 = .w
      rcases hi with rfl | rfl
      · unfold sw; rw [ite_eq_right (by omega)]; unfold ub; rw [h.w]; rfl
      · unfold sw; rw [ite_eq_left (by have := h.nb; omega)]; unfold ub; rw [h.b']; rfl
    · rw [ite_eq_right hr]
      split
      · rename_i h3
        have e : i = f := by
          rcases hi with e | e
          · exact e
          · have := h.nb; omega
        subst e
        show sw (ub b) i r = .e
        unfold sw; rw [ite_eq_right (by omega)]; unfold ub
        rcases h3.2 with rfl | rfl
        · rw [h.e1]; rfl
        · rw [h.e2]; rfl
      · trivial
  have all : ∀ P, (∀ i, i = P ∨ i = P + 1 → i = f ∨ i = g) → ∀ i < 8, ∀ r < 8, fitE (codeE P i r) (sw (ub b) i r) := by
    intro P hP i _ r _
    unfold codeE; split
    · exact key i r (hP i (by assumption))
    · trivial
  rcases h.nb with e | e
  · exact ⟨f, by omega, by unfold pfE; exact ite_eq_left hf, all f fun i hi => by omega⟩
  · exact ⟨g, by omega, by unfold pfE; rw [ite_eq_right (by omega)]; omega, all g fun i hi => by omega⟩

/-! ## The count -/

/-- Counting through a relation. -/
theorem card_rel {α β : Type} {A : α → Prop} {Q : β → Prop} {N : Nat} (h : CardLE Q N) (r : α → β → Prop) (h1 : ∀ a, A a → ∃ x, Q x ∧ r a x)
    (h2 : ∀ a a' x, A a → A a' → r a x → r a' x → a = a') : CardLE A N := by
  classical
  obtain ⟨f, f1, f2⟩ := h
  refine ⟨fun a => if ha : A a then f (h1 a ha).choose else 0, fun a ha => ?_, fun a a' ha ha' e => ?_⟩
  · simp only [ha, dite_true]; exact f1 _ (h1 a ha).choose_spec.1
  · simp only [ha, ha', dite_true] at e
    have := f2 _ _ (h1 a ha).choose_spec.1 (h1 a' ha').choose_spec.1 e
    exact h2 a a' _ ha ha' (h1 a ha).choose_spec.2 (by rw [this]; exact (h1 a' ha').choose_spec.2)

/-- Positions with a target and without a right. -/
def EpN (p : Position) : Prop := p.castling = ⟨false, false, false, false⟩ ∧ p.ep ≠ none ∧ Inv p ∧ NearCheck p ∧ KInv p ∧ (S1 1 p ∨ S2 1 p)

theorem side_board {p : Position} (h : EpN p) : R5.GB .white (sideB p.turn p.board) ∧ One 1 .white (sideB p.turn p.board) := by
  obtain ⟨_, _, hi, hn, hk, hs⟩ := h
  have hr := rul_of hs
  obtain ⟨b, tu, c, e⟩ := p
  have hg : R5.GB tu.opp b := by
    refine ⟨hi.board, hi.safe, ?_, hk⟩
    have : tu.opp.opp = tu := by cases tu <;> rfl
    rw [this]; exact hn
  have fin : ∀ {b : Board}, R5.GB .white b → Rul 1 .white b → R5.GB .white b ∧ One 1 .white b := fun hg hr => by
    obtain ⟨f, _, r, _, hk⟩ := king_at hg.inv.blackKing
    exact ⟨hg, one_of ⟨_, hk⟩ hr⟩
  cases tu with
  | black => exact fin hg hr
  | white => exact fin (GB_flp hg) (rul_flp hr)

theorem act_inj {g : R5.Sy} (hg : g.OK) {b b' : Board} (h : g.act b = g.act b') : b = b' := by
  have := congrArg g.act h
  rwa [act_act hg, act_act hg] at this

theorem sideB_inj {t : Color} {b b' : Board} (h : sideB t b = sideB t b') : b = b' := by
  cases t with
  | black => exact h
  | white => exact act_inj flp_ok h

theorem epN_part {N : Nat} (h : CardLE BdE N) (t : Color) (o : Bool) :
    CardLE (fun p => EpN p ∧ p.turn = t ∧ ∃ f g, p.ep = some (tgt p.turn f) ∧ Dbl (sideB p.turn p.board) f g ∧ (f % 2 == 1) = o) N := by
  let T : Board → Board := fun b => if o then R5.mir.act b else b
  let U : Nat → Nat := fun f => if o then 7 - f else f
  refine card_rel h (fun p x => x.2 = T (sideB t p.board) ∧ ∃ f < 8, p.ep = some (tgt t f) ∧ pfE x.1 = U f) ?_ ?_
  · rintro p ⟨hp, ht, f, g, he, hd, ho⟩
    obtain ⟨hg, h1⟩ := side_board hp
    rw [ht] at hg h1 hd he
    have hf := hd.hf
    cases o with
    | false =>
      have hf2 : f % 2 = 0 := by
        have : ¬ f % 2 = 1 := by simpa using ho
        omega
      obtain ⟨P, p1, p2, p3⟩ := hd.fit hf2
      exact ⟨(P, sideB t p.board), ⟨p1, hg.nrm, h1, p3⟩, rfl, f, hf, he, p2⟩
    | true =>
      have hf2 : f % 2 = 1 := by simpa using ho
      obtain ⟨P, p1, p2, p3⟩ := hd.mir.fit (by omega)
      have hm := GB_mir hg
      obtain ⟨_, _, _, _, hk⟩ := king_at hm.inv.blackKing
      exact ⟨(P, R5.mir.act (sideB t p.board)), ⟨p1, hm.nrm, one_of ⟨_, hk⟩ (rul_mir (.inl h1)), p3⟩, rfl, f, hf, he, p2⟩
  · rintro p q x ⟨hp, tp, _⟩ ⟨hq, tq, _⟩ ⟨a1, f, hf, a2, a3⟩ ⟨b1, f', hf', b2, b3⟩
    have hb : p.board = q.board := by
      apply sideB_inj (t := t)
      rw [a1] at b1
      cases o with
      | false => exact b1
      | true => exact act_inj mir_ok b1
    have hff : f = f' := by
      rw [a3] at b3
      cases o with
      | false => exact b3
      | true => simp only [U, ite_true] at b3; omega
    obtain ⟨b, tu, c, e⟩ := p
    obtain ⟨b', tu', c', e'⟩ := q
    have c1 := hp.1; have c2 := hq.1
    simp only at hb tp tq a2 b2 c1 c2
    subst hb tp tq a2 b2 c1 c2 hff
    rfl

/-- Positions with an en passant target and without a castling right. -/
theorem epN_card {cs : Nat → Nat → List Nat} (h : ∀ F < 8, ∀ R < 8, SqE F R (cs F R)) : CardLE EpN (4 * totalE cs) := by
  have hb := bdE_card h
  refine (((epN_part hb .white false).or (epN_part hb .white true)).or ((epN_part hb .black false).or (epN_part hb .black true))).mono (fun p hp => ?_) (by omega)
  obtain ⟨f, g, h1, h2⟩ := dbl_of hp.2.2.1.ep hp.2.1
  cases ht : p.turn with
  | white =>
    rw [ht] at h1 h2; left
    cases ho : (f % 2 == 1) with
    | false => exact .inl ⟨hp, rfl, f, g, h1, h2, ho⟩
    | true => exact .inr ⟨hp, rfl, f, g, h1, h2, ho⟩
  | black =>
    rw [ht] at h1 h2; right
    cases ho : (f % 2 == 1) with
    | false => exact .inl ⟨hp, rfl, f, g, h1, h2, ho⟩
    | true => exact .inr ⟨hp, rfl, f, g, h1, h2, ho⟩

end Chess.R7.Ep
