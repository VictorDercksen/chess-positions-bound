import ChessSolve.Box

/-! # Attacks that hold on every board of a box -/

namespace Chess.Box
open Chess

def orth (e : Nat) : Bool := Nat.blt e 4

/-- Men of colour `c` that attack along direction `e`. -/
def lineMask (c : Color) (e : Nat) : Nat :=
  match c, orth e with
  | .white, true => 48 | .white, false => 40
  | .black, true => 3072 | .black, false => 2560

def dirSet (e : Nat) : List (Int × Int) := if orth e then rookDirs else bishopDirs
def dirKind (e : Nat) : Kind := if orth e then .rook else .bishop

theorem lineMask_spec {c e x} (h : (lineMask c e).testBit (enc x) = true) :
    x = some ⟨c, dirKind e⟩ ∨ x = some ⟨c, .queen⟩ := by
  unfold lineMask dirKind at *
  cases x with
  | none => revert h; cases c <;> cases orth e <;> simp [enc] <;> decide
  | some q =>
    obtain ⟨a, k⟩ := q
    revert h
    cases c <;> cases orth e <;> cases a <;> cases k <;> simp [enc, code, kindIx] <;> decide

theorem lineMask_self {c e k} (h : k = dirKind e ∨ k = .queen) :
    (lineMask c e).testBit (code c k) = true := by
  unfold lineMask dirKind at *
  rcases h with h | h <;> subst h <;> cases c <;> cases orth e <;> decide

theorem vec_mem {e} (he : e ∈ dirs) : vec e ∈ dirSet e := by
  revert e; decide

theorem vec_surj {d} : (d ∈ rookDirs → ∃ e ∈ dirs, orth e = true ∧ vec e = d) ∧
    (d ∈ bishopDirs → ∃ e ∈ dirs, orth e = false ∧ vec e = d) ∧
    (d ∈ kingDirs → ∃ e ∈ dirs, vec e = d) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;>
    simp only [rookDirs, bishopDirs, kingDirs, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at h <;>
    revert h <;> intro h
  · rcases h with h | h | h | h <;> subst h
    · exact ⟨0, by decide, rfl, rfl⟩
    · exact ⟨1, by decide, rfl, rfl⟩
    · exact ⟨2, by decide, rfl, rfl⟩
    · exact ⟨3, by decide, rfl, rfl⟩
  · rcases h with h | h | h | h <;> subst h
    · exact ⟨4, by decide, rfl, rfl⟩
    · exact ⟨5, by decide, rfl, rfl⟩
    · exact ⟨6, by decide, rfl, rfl⟩
    · exact ⟨7, by decide, rfl, rfl⟩
  · rcases h with (h | h | h | h) | (h | h | h | h) <;> subst h
    · exact ⟨0, by decide, rfl⟩
    · exact ⟨1, by decide, rfl⟩
    · exact ⟨2, by decide, rfl⟩
    · exact ⟨3, by decide, rfl⟩
    · exact ⟨4, by decide, rfl⟩
    · exact ⟨5, by decide, rfl⟩
    · exact ⟨6, by decide, rfl⟩
    · exact ⟨7, by decide, rfl⟩

/-! ## Definite attacks -/

/-- Walking along `l`, the first man is certainly in `L`. -/
def walkHit (n L : Nat) : List Sq → Bool
  | [] => false
  | s :: r => sub (msk n s) (L ||| 1) &&
      (Nat.beq (msk n s &&& 1) 0 || walkHit n L r)

/-- The squares that can stop the attack found by `walkHit`: the path and the attacker. -/
def walkStop (n : Nat) : List Sq → List Sq
  | [] => []
  | s :: r => if Nat.beq (msk n s &&& 1) 0 then [s] else s :: walkStop n r

theorem and_one_testBit (a : Nat) (h : Nat.beq (a &&& 1) 0 = true) : a.testBit 0 = false := by
  cases hh : a.testBit 0 with
  | false => rfl
  | true => have := disj_spec (a := a) (b := 1) (i := 0) h hh; exact absurd this (by decide)

theorem or_one_spec {L i} (h : (L ||| 1).testBit i = true) : L.testBit i = true ∨ i = 0 := by
  rw [Nat.testBit_or, Bool.or_eq_true] at h
  rcases h with h | h
  · exact .inl h
  · exact .inr (one_testBit (i := 0) h)

/-- Only the squares in `walkStop` matter for the attack. -/
theorem walkHit_spec {n L} {b : Board} : ∀ l : List Sq, walkHit n L l = true →
    (∀ s ∈ walkStop n l, (msk n s).testBit (enc (b s)) = true) →
    ∃ x, firstMan b l = some x ∧ L.testBit (enc (some x)) = true
  | [], h, _ => by cases h
  | s :: r, h, hb => by
    simp only [walkHit, Bool.and_eq_true, Bool.or_eq_true] at h
    have hs : (msk n s).testBit (enc (b s)) = true := by
      apply hb; unfold walkStop; split <;> simp
    have h1 := or_one_spec (sub_spec h.1 hs)
    cases hx : b s with
    | some x =>
      rw [hx] at h1
      refine ⟨x, by simp [firstMan, hx], ?_⟩
      rcases h1 with h1 | h1
      · exact h1
      · exact absurd h1 (code_pos _ _)
    | none =>
      rw [hx] at hs
      have hz : Nat.beq (msk n s &&& 1) 0 ≠ true := fun hz => by
        rw [show enc none = 0 from rfl, and_one_testBit _ hz] at hs; cases hs
      rcases h.2 with h2 | h2
      · exact absurd h2 hz
      · obtain ⟨x, hx1, hx2⟩ := walkHit_spec r h2 fun t ht => by
          apply hb; unfold walkStop; rw [ite_eq_right hz]; exact List.mem_cons_of_mem _ ht
        refine ⟨x, ?_, hx2⟩
        simpa [firstMan, hx] using hx1

/-- Every square in `walkStop` can only hold a man of `L` or nothing. -/
theorem walkStop_sub {n L} : ∀ l : List Sq, walkHit n L l = true →
    ∀ s ∈ walkStop n l, sub (msk n s) (L ||| 1) = true
  | [], h, _, _ => by cases h
  | t :: r, h, s, hs => by
    simp only [walkHit, Bool.and_eq_true, Bool.or_eq_true] at h
    unfold walkStop at hs
    split at hs
    · rw [List.mem_singleton.1 hs]; exact h.1
    · rename_i hz
      rcases List.mem_cons.1 hs with e | e
      · rw [e]; exact h.1
      · rcases h.2 with h2 | h2
        · exact absurd h2 hz
        · exact walkStop_sub r h2 s e

theorem attacked_line {b : Board} {c : Color} {t : Sq} {e : Nat} (he : e ∈ dirs) {x}
    (h : firstMan b (rayT t e) = some x) (hL : (lineMask c e).testBit (enc (some x)) = true) :
    attacked b c t = true := by
  rw [rayT_eq t e he] at h
  have hv := vec_mem he
  have hx := lineMask_spec hL
  simp only [attacked, Bool.or_eq_true, List.any_eq_true]
  unfold dirSet at hv; unfold dirKind at hx
  cases ho : orth e with
  | true =>
    simp only [ho, ite_true] at hv hx
    refine .inl (.inr ⟨vec e, hv, ?_⟩)
    rw [h]; rcases hx with hx | hx <;> rw [hx] <;> simp
  | false =>
    simp only [ho] at hv hx
    refine .inr ⟨vec e, by simpa using hv, ?_⟩
    rw [h]; rcases hx with hx | hx <;> rw [hx] <;> simp

theorem attacked_knight {b : Board} {c : Color} {t s : Sq} (h : s ∈ knT t)
    (hs : b s = some ⟨c, .knight⟩) : attacked b c t = true := by
  obtain ⟨d, hd, h1⟩ := List.any_eq_true.1 ((mem_knT t s).1 h)
  have h1 : shift t d = some s := by simpa using h1
  simp only [attacked, Bool.or_eq_true, List.any_eq_true]
  exact .inl (.inl (.inl (.inl ⟨d, hd, by simp [h1, hs]⟩)))

theorem attacked_king {b : Board} {c : Color} {t s : Sq} (h : s ∈ kgT t)
    (hs : b s = some ⟨c, .king⟩) : attacked b c t = true := by
  obtain ⟨d, hd, h1⟩ := List.any_eq_true.1 ((mem_kgT t s).1 h)
  have h1 : shift t d = some s := by simpa using h1
  simp only [attacked, Bool.or_eq_true, List.any_eq_true]
  exact .inl (.inl (.inl (.inr ⟨d, hd, by simp [h1, hs]⟩)))

theorem attacked_pawn {b : Board} {c : Color} {t s : Sq} (h : s ∈ pawnT c t)
    (hs : b s = some ⟨c, .pawn⟩) : attacked b c t = true := by
  simp only [attacked, Bool.or_eq_true, List.any_eq_true]
  refine .inl (.inl (.inr ?_))
  rcases (mem_pawnT c t s).1 h with h1 | h1
  · exact ⟨_, List.mem_cons_self .., by simp [h1, hs]⟩
  · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), by simp [h1, hs]⟩

/-- Where the check comes from. -/
inductive Hint
  | line (e : Nat)
  | knight (s : Sq)
  | pawn (s : Sq)

def hit (n : Nat) (c : Color) (t : Sq) : Hint → Bool
  | .line e => Nat.blt e 8 && walkHit n (lineMask c e) (rayT t e)
  | .knight s => (knT t).contains s && Nat.beq (msk n s) (one (code c .knight))
  | .pawn s => (pawnT c t).contains s && Nat.beq (msk n s) (one (code c .pawn))

def stop (n : Nat) (t : Sq) : Hint → List Sq
  | .line e => walkStop n (rayT t e)
  | .knight s => [s]
  | .pawn s => [s]

theorem mem_dirs {e} (h : Nat.blt e 8 = true) : e ∈ dirs := by
  have : e < 8 := by simpa [Nat.blt_eq] using h
  match e, this with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => decide

theorem hit_spec {n c t} (h : Hint) (hh : hit n c t h = true) {b : Board}
    (hb : ∀ s ∈ stop n t h, (msk n s).testBit (enc (b s)) = true) : attacked b c t = true := by
  cases h with
  | line e =>
    simp only [hit, Bool.and_eq_true] at hh
    obtain ⟨x, h1, h2⟩ := walkHit_spec _ hh.2 hb
    exact attacked_line (mem_dirs hh.1) h1 h2
  | knight s =>
    simp only [hit, Bool.and_eq_true] at hh
    have := hb s (List.mem_singleton.2 rfl)
    rw [Nat.eq_of_beq_eq_true hh.2] at this
    exact attacked_knight (by simpa using hh.1) (enc_eq_code (one_testBit this))
  | pawn s =>
    simp only [hit, Bool.and_eq_true] at hh
    have := hb s (List.mem_singleton.2 rfl)
    rw [Nat.eq_of_beq_eq_true hh.2] at this
    exact attacked_pawn (by simpa using hh.1) (enc_eq_code (one_testBit this))

/-- The square `t` is attacked by `c` on every board of the box (full search). -/
def surely (n : Nat) (c : Color) (t : Sq) : Bool :=
  (dirs.any fun e => walkHit n (lineMask c e) (rayT t e)) ||
  ((knT t).any fun s => Nat.beq (msk n s) (one (code c .knight))) ||
  ((pawnT c t).any fun s => Nat.beq (msk n s) (one (code c .pawn))) ||
  ((kgT t).any fun s => Nat.beq (msk n s) (one (code c .king)))

theorem surely_spec {n c t b} (h : surely n c t = true) (hb : Mem n b) : attacked b c t = true := by
  simp only [surely, Bool.or_eq_true, List.any_eq_true] at h
  have single : ∀ {s k}, Nat.beq (msk n s) (one (code c k)) = true → b s = some ⟨c, k⟩ :=
    fun {s k} e => by
      have := hb s; rw [Nat.eq_of_beq_eq_true e] at this
      exact enc_eq_code (one_testBit this)
  rcases h with ((⟨e, he, h⟩ | ⟨s, hs, h⟩) | ⟨s, hs, h⟩) | ⟨s, hs, h⟩
  · obtain ⟨x, h1, h2⟩ := walkHit_spec _ h fun s _ => hb s
    exact attacked_line he h1 h2
  · exact attacked_knight hs (single h)
  · exact attacked_pawn hs (single h)
  · exact attacked_king hs (single h)

/-! ## Squares that are certainly not attacked -/

/-- No man of `L` can be the first one met along the list. -/
def walkSafe (n L : Nat) : List Sq → Bool
  | [] => true
  | s :: r => disj (msk n s) L && (Nat.beq (msk n s &&& 1) 0 || walkSafe n L r)

theorem walkSafe_spec {n L} {b : Board} (hb : Mem n b) : ∀ l : List Sq, walkSafe n L l = true →
    ∀ x, firstMan b l = some x → L.testBit (enc (some x)) = false
  | [], _, x, h => by simp [firstMan] at h
  | s :: r, h, x, hx => by
    simp only [walkSafe, Bool.and_eq_true, Bool.or_eq_true] at h
    cases hs : b s with
    | some y =>
      have : y = x := by simpa [firstMan, hs] using hx
      rw [← this, ← hs]; exact disj_spec h.1 (hb s)
    | none =>
      have hz : Nat.beq (msk n s &&& 1) 0 ≠ true := fun hz => by
        have := hb s; rw [hs, show enc none = 0 from rfl, and_one_testBit _ hz] at this; cases this
      rcases h.2 with h2 | h2
      · exact absurd h2 hz
      · exact walkSafe_spec hb r h2 x (by simpa [firstMan, hs] using hx)

/-- The square `t` is attacked by `c` on no board of the box. -/
def never (n : Nat) (c : Color) (t : Sq) : Bool :=
  (dirs.all fun e => walkSafe n (lineMask c e) (rayT t e)) &&
  ((knT t).all fun s => disj (msk n s) (one (code c .knight))) &&
  ((pawnT c t).all fun s => disj (msk n s) (one (code c .pawn))) &&
  ((kgT t).all fun s => disj (msk n s) (one (code c .king)))

theorem never_spec {n c t b} (h : never n c t = true) (hb : Mem n b) : attacked b c t = false := by
  simp only [never, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have no : ∀ {s k}, disj (msk n s) (one (code c k)) = true → b s ≠ some ⟨c, k⟩ :=
    fun {s k} hd e => by
      have := disj_spec hd (hb s); rw [e] at this
      exact absurd (one_self (code c k)) (by rw [show enc (some ⟨c, k⟩) = code c k from rfl] at this; rw [this]; decide)
  have ln : ∀ e ∈ dirs, ∀ k, (k = dirKind e ∨ k = .queen) → firstMan b (ray t (vec e)) ≠ some ⟨c, k⟩ :=
    fun e he k hk hf => by
      have := walkSafe_spec hb _ (h1 e he) _ (by rw [rayT_eq t e he]; exact hf)
      rw [show enc (some (⟨c, k⟩ : Piece)) = code c k from rfl, lineMask_self hk] at this; cases this
  cases ha : attacked b c t with
  | false => rfl
  | true =>
    exfalso
    simp only [attacked, Bool.or_eq_true, List.any_eq_true] at ha
    rcases ha with (((⟨d, hd, h⟩ | ⟨d, hd, h⟩) | ⟨d, hd, h⟩) | ⟨d, hd, h⟩) | ⟨d, hd, h⟩
    · cases hs : shift t d with
      | none => rw [hs] at h; simp at h
      | some s =>
        rw [hs] at h
        exact no (h2 s ((mem_knT t s).2 (List.any_eq_true.2 ⟨d, hd, by simp [hs]⟩))) (by simpa using h)
    · cases hs : shift t d with
      | none => rw [hs] at h; simp at h
      | some s =>
        rw [hs] at h
        exact no (h4 s ((mem_kgT t s).2 (List.any_eq_true.2 ⟨d, hd, by simp [hs]⟩))) (by simpa using h)
    · cases hs : shift t d with
      | none => rw [hs] at h; simp at h
      | some s =>
        rw [hs] at h
        refine no (h3 s ((mem_pawnT c t s).2 ?_)) (by simpa using h)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with hd | hd <;> subst hd
        · exact .inl hs
        · exact .inr hs
    · obtain ⟨e, he, ho, hv⟩ := (vec_surj (d := d)).1 hd
      subst hv
      have h := h
      rcases (by simpa using h : firstMan b (ray t (vec e)) = some ⟨c, .rook⟩ ∨
        firstMan b (ray t (vec e)) = some ⟨c, .queen⟩) with h | h
      · exact ln e he _ (.inl (by simp [dirKind, ho])) h
      · exact ln e he _ (.inr rfl) h
    · obtain ⟨e, he, ho, hv⟩ := (vec_surj (d := d)).2.1 hd
      subst hv
      rcases (by simpa using h : firstMan b (ray t (vec e)) = some ⟨c, .bishop⟩ ∨
        firstMan b (ray t (vec e)) = some ⟨c, .queen⟩) with h | h
      · exact ln e he _ (.inl (by simp [dirKind, ho])) h
      · exact ln e he _ (.inr rfl) h

end Chess.Box
