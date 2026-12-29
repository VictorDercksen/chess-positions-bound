import ChessSolve.BoxAttack

/-! # Moves on boxes -/

namespace Chess.Box
open Chess

/-- All men of a colour. -/
def allMask : Color → Nat
  | .white => 126
  | .black => 8064

theorem allMask_spec {c x} (h : (allMask c).testBit (enc x) = true) : ∃ q, x = some q ∧ q.color = c := by
  cases x with
  | none => revert h; cases c <;> decide
  | some q =>
    obtain ⟨a, k⟩ := q
    refine ⟨_, rfl, ?_⟩
    revert h; cases c <;> cases a <;> cases k <;> decide

theorem allMask_self (c k) : (allMask c).testBit (code c k) = true := by
  cases c <;> cases k <;> decide

/-- The board after a move that is neither en passant nor castling. -/
theorem moveBoard_simple {p : Position} {m : Move} {q : Piece} (hq : p.board m.src = some q)
    (h1 : ¬ (q.kind = .pawn ∧ file m.src ≠ file m.dst ∧ p.board m.dst = none))
    (h2 : ¬ (q.kind = .king ∧ file m.src = 4 ∧ (file m.dst = 6 ∨ file m.dst = 2))) :
    moveBoard p m = setSq (setSq p.board m.src none) m.dst
      (some (match m.promo with | some k => ⟨q.color, k⟩ | none => q)) := by
  unfold moveBoard
  simp only [hq]
  have a : (q.kind == .pawn && file m.src != file m.dst && p.board m.dst == none) = false := by
    cases ha : (q.kind == .pawn && file m.src != file m.dst && p.board m.dst == none) with
    | false => rfl
    | true =>
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at ha
      exact absurd ⟨ha.1.1, ha.1.2, ha.2⟩ h1
  have b : (q.kind == .king && file m.src == 4 && file m.dst == 6) = false := by
    cases ha : (q.kind == .king && file m.src == 4 && file m.dst == 6) with
    | false => rfl
    | true =>
      simp only [Bool.and_eq_true, beq_iff_eq] at ha
      exact absurd ⟨ha.1.1, ha.1.2, .inl ha.2⟩ h2
  have c : (q.kind == .king && file m.src == 4 && file m.dst == 2) = false := by
    cases ha : (q.kind == .king && file m.src == 4 && file m.dst == 2) with
    | false => rfl
    | true =>
      simp only [Bool.and_eq_true, beq_iff_eq] at ha
      exact absurd ⟨ha.1.1, ha.1.2, .inr ha.2⟩ h2
  simp only [a, b, c]
  cases m.promo <;> rfl

theorem kgT_file : ∀ s t : Sq, t ∈ kgT s → ¬ (file s = 4 ∧ (file t = 6 ∨ file t = 2)) := by
  decide +kernel

theorem slideOk_of {b : Board} {ds s d e} (he : e ∈ ds) (hd : d ∈ ray s e)
    (h : ∀ x ∈ (ray s e).takeWhile (· != d), b x = none) : slideOk b ds s d = true := by
  refine List.any_eq_true.2 ⟨e, he, ?_⟩
  simp only [Bool.and_eq_true, List.all_eq_true]
  exact ⟨by simpa using hd, fun x hx => by simp [h x hx]⟩

theorem slideOk_spec {b : Board} {ds s d} (h : slideOk b ds s d = true) :
    ∃ e ∈ ds, d ∈ ray s e ∧ ∀ x ∈ (ray s e).takeWhile (· != d), b x = none := by
  obtain ⟨e, he, h1⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true, List.all_eq_true] at h1
  exact ⟨e, he, by simpa using h1.1, fun x hx => by simpa using h1.2 x hx⟩

/-! ## Moves of the winning side -/

inductive Shape | line (e : Nat) | knight | king | push | cap

def promoOk (c : Color) (dst : Sq) (pr : Option Kind) : Bool :=
  if rank dst == lastRank c then isPromo pr else pr == none

/-- The move is possible on every board of the box, apart from the safety of the mover's king. -/
def okMove (n : Nat) (c : Color) (src dst : Sq) (pr : Option Kind) (sh : Shape) : Bool :=
  disj (msk n dst) (allMask c) &&
  match sh with
  | .line e => Nat.blt e 8 && sub (msk n src) (lineMask c e) && (pr == none) &&
      (rayT src e).contains dst && ((rayT src e).takeWhile (· != dst)).all fun x => Nat.beq (msk n x) 1
  | .knight => Nat.beq (msk n src) (one (code c .knight)) && (pr == none) && (knT src).contains dst
  | .king => Nat.beq (msk n src) (one (code c .king)) && (pr == none) && (kgT src).contains dst
  | .push => Nat.beq (msk n src) (one (code c .pawn)) && promoOk c dst pr &&
      (shift src (0, fwd c) == some dst) && Nat.beq (msk n dst) 1
  | .cap => Nat.beq (msk n src) (one (code c .pawn)) && promoOk c dst pr &&
      (pawnT c dst).contains src && Nat.beq (msk n dst &&& 1) 0

def after (n : Nat) (c : Color) (src dst : Sq) (pr : Option Kind) : Nat :=
  put (put n src 1) dst (match pr with | some k => one (code c k) | none => msk n src)

theorem pawnT_back : ∀ (c : Color) (t s : Sq), s ∈ pawnT c t →
    (shift s (1, fwd c) = some t ∨ shift s (-1, fwd c) = some t) ∧
      shift s (0, 2 * fwd c) ≠ some t := by
  intro c; cases c <;> decide +kernel

theorem push_file : ∀ (c : Color) (s t : Sq), shift s (0, fwd c) = some t →
    file s = file t ∧ shift s (0, 2 * fwd c) ≠ some t := by
  intro c; cases c <;> decide +kernel

theorem one_mem {n b s i} (hb : Mem n b) (h : Nat.beq (msk n s) (one i) = true) : enc (b s) = i := by
  have := hb s; rw [Nat.eq_of_beq_eq_true h] at this; exact one_testBit this

theorem empty_mem {n b s} (hb : Mem n b) (h : Nat.beq (msk n s) 1 = true) : b s = none :=
  enc_eq_zero (one_mem (i := 0) hb h)

theorem newEp_none {p m q} (hq : p.board m.src = some q)
    (h : q.kind = .pawn → shift m.src (0, 2 * fwd p.turn) ≠ some m.dst) : newEp p m = none := by
  unfold newEp
  split
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    rw [hq] at hc
    have : q = ⟨p.turn, .pawn⟩ := by simpa using hc.1.1
    exact absurd hc.1.2 (h (by rw [this]))
  · rfl

theorem okMove_spec {n c src dst pr sh} (h : okMove n c src dst pr sh = true) {p : Position}
    (hb : Mem n p.board) (ht : p.turn = c) :
    pseudoLegal p ⟨src, dst, pr⟩ = true ∧ Mem (after n c src dst pr) (moveBoard p ⟨src, dst, pr⟩) ∧
      newEp p ⟨src, dst, pr⟩ = none := by
  simp only [okMove, Bool.and_eq_true] at h
  obtain ⟨hd, h⟩ := h
  -- the target does not hold a man of the mover
  have free : ((p.board dst).any fun q => q.color == c) = false := by
    cases hx : p.board dst with
    | none => rfl
    | some q =>
      have h1 := disj_spec hd (hb dst)
      rw [hx] at h1
      cases hc : (q.color == c) with
      | false => simp [hc]
      | true =>
        have hc : q.color = c := by simpa using hc
        rw [show enc (some q) = code q.color q.kind from rfl, hc, allMask_self] at h1; cases h1
  have memAfter : ∀ {q : Piece}, p.board src = some q → q.color = c →
      ¬ (q.kind = .pawn ∧ file src ≠ file dst ∧ p.board dst = none) →
      ¬ (q.kind = .king ∧ file src = 4 ∧ (file dst = 6 ∨ file dst = 2)) →
      Mem (after n c src dst pr) (moveBoard p ⟨src, dst, pr⟩) := by
    intro q hq hc h1 h2
    rw [moveBoard_simple (m := ⟨src, dst, pr⟩) hq h1 h2]
    have h0 : Mem (put n src 1) (setSq p.board src none) := mem_setSq hb src (by decide) (by decide)
    unfold after
    cases pr with
    | none => exact mem_setSq h0 dst (msk_lt _ _) (by have := hb src; rw [hq] at this; exact this)
    | some k =>
      refine mem_setSq h0 dst (one_lt (code_lt _ _)) ?_
      show (one (code c k)).testBit (code q.color k) = true
      rw [hc]; exact one_self _
  cases sh with
  | line e =>
    simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨he, hs⟩, hp⟩, hr⟩, hw⟩ := h
    have he := mem_dirs he
    have hr : dst ∈ rayT src e := by simpa using hr
    have hw : ∀ x ∈ (ray src (vec e)).takeWhile (· != dst), p.board x = none := fun x hx =>
      empty_mem hb (hw x (by rw [rayT_eq src e he]; exact hx))
    rw [rayT_eq src e he] at hr
    subst hp
    have hv := vec_mem he
    rcases lineMask_spec (sub_spec hs (hb src)) with hq | hq
    · refine ⟨?_, memAfter hq rfl ?_ ?_, newEp_none (m := ⟨src, dst, none⟩) hq ?_⟩
      · unfold dirKind at hq; unfold dirSet at hv
        cases ho : orth e with
        | true =>
          simp only [ho, ite_true] at hq hv
          simp only [pseudoLegal, hq, ht, free]; simp [slideOk_of hv hr hw]
        | false =>
          simp only [ho] at hq hv
          have hq : p.board src = some ⟨c, .bishop⟩ := by simpa using hq
          simp only [pseudoLegal, hq, ht, free]; simp [slideOk_of (by simpa using hv) hr hw]
      · rintro ⟨h, -⟩; revert h; unfold dirKind; split <;> simp
      · rintro ⟨h, -⟩; revert h; unfold dirKind; split <;> simp
      · intro h; revert h; unfold dirKind; split <;> simp
    · refine ⟨?_, memAfter hq rfl (by simp) (by simp), newEp_none (m := ⟨src, dst, none⟩) hq (by simp)⟩
      have hv : vec e ∈ kingDirs := by
        unfold dirSet at hv; unfold kingDirs
        split at hv
        · exact List.mem_append_left _ hv
        · exact List.mem_append_right _ hv
      simp only [pseudoLegal, hq, ht, free]; simp [slideOk_of hv hr hw]
  | knight =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hs, hp⟩, hr⟩ := h
    subst hp
    have hq := enc_eq_code (one_mem hb hs)
    have hr := (mem_knT src dst).1 (by simpa using hr)
    exact ⟨by simp only [pseudoLegal, hq, ht, free]; simp [hr],
      memAfter hq rfl (by simp) (by simp), newEp_none (m := ⟨src, dst, none⟩) hq (by simp)⟩
  | king =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hs, hp⟩, hr⟩ := h
    subst hp
    have hq := enc_eq_code (one_mem hb hs)
    have hr : dst ∈ kgT src := by simpa using hr
    have hr' := (mem_kgT src dst).1 hr
    exact ⟨by simp only [pseudoLegal, hq, ht, free]; simp [hr'],
      memAfter hq rfl (by simp) (fun h => kgT_file _ _ hr h.2),
      newEp_none (m := ⟨src, dst, none⟩) hq (by simp)⟩
  | push =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨hs, hp⟩, hr⟩, he⟩ := h
    have hq := enc_eq_code (one_mem hb hs)
    have he := empty_mem hb he
    refine ⟨?_, memAfter hq rfl (fun h => h.2.1 (push_file c _ _ hr).1) (by simp),
      newEp_none (m := ⟨src, dst, pr⟩) hq (fun _ => by rw [ht]; exact (push_file c _ _ hr).2)⟩
    unfold promoOk at hp
    simp only [pseudoLegal, hq, ht, free, pawnOk]
    simp [hr, he]
    simpa using hp
  | cap =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨hs, hp⟩, hr⟩, he⟩ := h
    have hq := enc_eq_code (one_mem hb hs)
    have hr := pawnT_back c dst src (by simpa using hr)
    have hne : p.board dst ≠ none := fun e => by
      have := hb dst; rw [e, show enc none = 0 from rfl, and_one_testBit _ he] at this; cases this
    refine ⟨?_, memAfter hq rfl (fun h => hne h.2.2) (by simp),
      newEp_none (m := ⟨src, dst, pr⟩) hq (fun _ => by rw [ht]; exact hr.2)⟩
    unfold promoOk at hp
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 hne
    have hxc : x.color = c.opp := by
      rw [hx] at free
      rcases Color.eq_or_opp c x.color with h | h
      · simp [h] at free
      · exact h
    simp only [pseudoLegal, hq, ht, free, pawnOk]
    simp [hx, hxc]
    exact ⟨by simpa using hp, by simpa using hr.1⟩

end Chess.Box
