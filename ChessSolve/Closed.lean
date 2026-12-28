import ChessSolve.FastPos
import ChessSolve.Bare
import Std.Data.HashSet.Lemmas

/-! # A checker for claims that a side does not lose

The certificate is a list of positions with `c` to move, each with one move. The list is closed if after the move every
reply leads back into the list or into a set that is already known to be safe (a leaf). `closed_sound` holds for every
list. A leaf test can be any test that is proved to accept only positions of a safe set, for example a bare enemy king. -/

namespace Chess

deriving instance DecidableEq for FPos

def kindCode : Kind → UInt64
  | .pawn => 1 | .knight => 2 | .bishop => 3 | .rook => 4 | .queen => 5 | .king => 6

def pieceCode : Option Piece → UInt64
  | none => 0
  | some ⟨.white, k⟩ => kindCode k
  | some ⟨.black, k⟩ => 8 + kindCode k

instance : Hashable FPos where
  hash p := p.arr.toArray.foldl (fun h x => (h ^^^ pieceCode x) * 0x100000001b3)
    (if p.turn == .white then 0xcbf29ce484222325 else 0x9E3779B97F4A7C15)

/-- A test that accepts only positions of a set that is safe for `c`. -/
structure Leaf (c : Color) where
  test : FPos → Bool
  set : Position → Prop
  safe : SafeSet c set
  ok : ∀ p, test p = true → set p.pos

def allRepliesV (p : FPos) (f : Move → Bool) : Bool :=
  allSq.all fun s =>
    match p.arr[s.val] with
    | none => true
    | some q => !(q.color == p.turn) || (dests p.arr.board q.kind s).all fun d =>
        (!legalV p ⟨s, d, none⟩ || f ⟨s, d, none⟩) &&
        (!(q.kind == .pawn && rank d == lastRank p.turn) ||
          allKinds.all fun k => !legalV p ⟨s, d, k⟩ || f ⟨s, d, k⟩)

theorem allRepliesV_spec {p : FPos} {f} (h : allRepliesV p f = true) (m : Move)
    (hl : legal p.pos m = true) : f m = true := by
  refine allMovesOk_spec (p := p.pos) (f := f) ?_ m hl
  rw [← h]
  simp only [allMovesOk, allRepliesV, legalV_eq]
  rfl

/-- One line of the list: the move is legal and every reply is covered; or it is stalemate. -/
def entryOk (c : Color) (S : Std.HashSet FPos) (L : Leaf c) (e : FPos × Option Move) : Bool :=
  e.1.turn == c &&
  match e.2 with
  | none => kingSafeV e.1.arr c && allRepliesV e.1 fun _ => false
  | some m => legalV e.1 m &&
    let q := applyV e.1 m
    L.test q || allRepliesV q fun r => let z := applyV q r; S.contains z || L.test z

def closed (c : Color) (L : Leaf c) (l : List (FPos × Option Move)) : Bool :=
  let S := Std.HashSet.ofList (l.map Prod.fst)
  l.all (entryOk c S L)

/-- The positions that a closed list covers. -/
def Covered (c : Color) (L : Leaf c) (l : List (FPos × Option Move)) (p : Position) : Prop :=
  L.set p ∨ (∃ e ∈ l, e.1.pos = p) ∨
  (p.turn = c.opp ∧ ∀ m, legal p m = true → L.set (apply p m) ∨ ∃ e ∈ l, e.1.pos = apply p m)

theorem closed_safe {c : Color} {L : Leaf c} {l : List (FPos × Option Move)} (h : closed c L l = true) :
    SafeSet c (Covered c L l) := by
  have key : ∀ e ∈ l, entryOk c (Std.HashSet.ofList (l.map Prod.fst)) L e = true := List.all_eq_true.1 h
  have mem : ∀ z : FPos, (Std.HashSet.ofList (l.map Prod.fst)).contains z = true → ∃ e ∈ l, e.1.pos = z.pos := by
    intro z hz
    rw [Std.HashSet.contains_ofList] at hz
    have hz : z ∈ l.map Prod.fst := by simpa using hz
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hz
    exact ⟨e, he, rfl⟩
  have turn : ∀ e ∈ l, e.1.pos.turn = c := by
    intro e he
    have := key e he
    simp only [entryOk, Bool.and_eq_true, beq_iff_eq] at this
    exact this.1
  refine ⟨?_, ?_, ?_⟩
  · intro p hp ht hm
    rcases hp with hp | ⟨e, he, rfl⟩ | hp
    · exact L.safe.notMated p hp ht hm
    · have := key e he
      simp only [entryOk, Bool.and_eq_true] at this
      have h2 := this.2
      cases hm2 : e.2 with
      | none =>
        rw [hm2] at h2
        simp only [Bool.and_eq_true, kingSafeV_eq] at h2
        have := hm.2; rw [ht] at this
        exact absurd h2.1 (by simpa [FPos.pos] using this)
      | some m =>
        rw [hm2] at h2
        simp only [Bool.and_eq_true, legalV_eq] at h2
        rw [hm.1 m] at h2; exact absurd h2.1 (by simp)
    · rw [ht] at hp; exact Color.ne_opp c hp.1
  · intro p hp ht hx
    rcases hp with hp | ⟨e, he, rfl⟩ | hp
    · obtain ⟨m, h1, h2⟩ := L.safe.own p hp ht hx
      exact ⟨m, h1, .inl h2⟩
    · have := key e he
      simp only [entryOk, Bool.and_eq_true] at this
      have h2 := this.2
      cases hm2 : e.2 with
      | none =>
        rw [hm2] at h2
        simp only [Bool.and_eq_true] at h2
        obtain ⟨m, hl⟩ := hx
        have := allRepliesV_spec h2.2 m hl; cases this
      | some m =>
        rw [hm2] at h2
        simp only [Bool.and_eq_true, legalV_eq, Bool.or_eq_true] at h2
        refine ⟨m, h2.1, ?_⟩
        rw [← applyV_eq]
        rcases h2.2 with h3 | h3
        · exact .inl (L.ok _ h3)
        · refine .inr (.inr ⟨?_, fun r hr => ?_⟩)
          · have : e.1.turn = c := turn e he
            simp only [applyV, FPos.pos, this]
          · have := allRepliesV_spec h3 r hr
            simp only [Bool.or_eq_true] at this
            rw [← applyV_eq]
            rcases this with h4 | h4
            · exact .inr (mem _ h4)
            · exact .inl (L.ok _ h4)
    · rw [ht] at hp; exact absurd hp.1 (Color.ne_opp c)
  · intro p hp ht m hl
    rcases hp with hp | ⟨e, he, rfl⟩ | hp
    · exact .inl (L.safe.other p hp ht m hl)
    · have := turn e he; rw [ht] at this; exact absurd this.symm (Color.ne_opp c)
    · rcases hp.2 m hl with h1 | h1
      · exact .inl h1
      · exact .inr (.inl h1)

/-- **From every position of a closed list the opponent has no forced win.** -/
theorem closed_sound {c : Color} {L : Leaf c} {l : List (FPos × Option Move)} (h : closed c L l = true)
    {e} (he : e ∈ l) : ¬ Wins c.opp e.1.pos :=
  fun hw => (closed_safe h).not_wins hw (.inr (.inl ⟨e, he, rfl⟩))

/-! ## The leaf test: the opponent has only a king -/

def bareV (c : Color) (p : FPos) : Bool :=
  (allSq.all fun s => match p.arr[s.val] with
    | none => true
    | some q => !(q.color == c) || q.kind == .king) &&
  !p.castling.kingside c && !p.castling.queenside c && (p.turn == c || kingSafeV p.arr c)

theorem bareV_ok {c : Color} {p : FPos} (h : bareV c p = true) : Bare c p.pos := by
  simp only [bareV, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨fun s k hs => ?_, ⟨h2, h3⟩, fun ht => ?_⟩
  · have := List.all_eq_true.1 h1 s (List.mem_finRange _)
    have hs : p.arr[s.val] = some ⟨c, k⟩ := hs
    simpa [hs] using this
  · rcases h4 with h4 | h4
    · have ht : p.turn = c.opp := ht
      rw [h4] at ht; exact absurd ht (Color.ne_opp c)
    · rw [kingSafeV_eq] at h4; exact h4

def bareLeaf (c : Color) : Leaf c where
  test := bareV c.opp
  set := Bare c.opp
  safe := by have := bare_safe c.opp; rwa [Color.opp_opp] at this
  ok _ h := bareV_ok h

end Chess
