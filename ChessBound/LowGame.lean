import ChessBound.LowBox

/-!
# Replaying a game in the kernel, and the final statement

A position is coded as one number, so that the board stays a small term during the replay.
After each move the code is decoded again and compared; nothing about the code is trusted.
-/

namespace Chess.Low

def code : Option Piece → Nat
  | none => 0
  | some ⟨c, k⟩ =>
    (match c with | .white => 0 | .black => 6) +
    match k with
    | .pawn => 1 | .knight => 2 | .bishop => 3 | .rook => 4 | .queen => 5 | .king => 6

def men : Nat → Option Piece
  | 1 => some ⟨.white, .pawn⟩
  | 2 => some ⟨.white, .knight⟩
  | 3 => some ⟨.white, .bishop⟩
  | 4 => some ⟨.white, .rook⟩
  | 5 => some ⟨.white, .queen⟩
  | 6 => some ⟨.white, .king⟩
  | 7 => some ⟨.black, .pawn⟩
  | 8 => some ⟨.black, .knight⟩
  | 9 => some ⟨.black, .bishop⟩
  | 10 => some ⟨.black, .rook⟩
  | 11 => some ⟨.black, .queen⟩
  | 12 => some ⟨.black, .king⟩
  | _ => none

def dec (n : Nat) : Position where
  board s := men ((n >>> (4 * s.val)) % 16)
  turn := if n.testBit 256 then .black else .white
  castling := ⟨n.testBit 257, n.testBit 258, n.testBit 259, n.testBit 260⟩
  ep := let e := n >>> 261; if h : e - 1 < 64 then if e = 0 then none else some ⟨e - 1, h⟩ else none

def bitN (b : Bool) (i : Nat) : Nat := if b then 2 ^ i else 0

def enc (p : Position) : Nat :=
  allSq.foldl (fun a s => a + code (p.board s) <<< (4 * s.val)) 0 +
  bitN (p.turn == .black) 256 + bitN p.castling.wk 257 + bitN p.castling.wq 258 +
  bitN p.castling.bk 259 + bitN p.castling.bq 260 +
  (match p.ep with | none => 0 | some s => s.val + 1) <<< 261

def same (p q : Position) : Bool :=
  (allSq.all fun s => p.board s == q.board s) && p.turn == q.turn &&
    p.castling == q.castling && p.ep == q.ep

theorem eq_of_same {p q : Position} (h : same p q = true) : p = q := by
  simp only [same, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  cases p; cases q
  simp only [Position.mk.injEq]
  exact ⟨funext fun s => h1 s (by simp [allSq]), h2, h3, h4⟩

/-- The code after the moves, or `0` if some move is not legal. -/
noncomputable def play : List Move → Nat → Nat
  | [], n => n
  | m :: l, n =>
    if pseudoLegal (dec n) m then
      force (enc (apply (dec n) m)) fun n' =>
        if same (dec n') (apply (dec n) m) && kingSafe (dec n').board (dec n).turn then play l n'
        else 0
    else 0

theorem play_reach : ∀ {l : List Move} {n : Nat}, Reachable (dec n) → play l n ≠ 0 →
    Reachable (dec (play l n))
  | [], _, h, _ => h
  | m :: l, n, h, h0 => by
    simp only [play, force_eq, Bool.and_eq_true] at h0 ⊢
    split at h0
    · rename_i h1
      rw [ite_eq_left h1]
      split at h0
      · rename_i h2
        rw [ite_eq_left h2]
        refine play_reach ?_ h0
        have h3 := h2.2
        rw [eq_of_same h2.1] at h3 ⊢
        exact h.step (by rw [legal, h1]; exact h3)
      · exact (h0 rfl).elim
    · exact (h0 rfl).elim

theorem play_next {l : List Move} {n k : Nat} (hr : Reachable (dec n))
    (h : play l n = k ∧ k ≠ 0) : Reachable (dec k) := by
  obtain ⟨rfl, h0⟩ := h
  exact play_reach hr h0

theorem dec_initial : dec (enc initial) = initial := eq_of_same (by decide +kernel)

theorem reach_initial : Reachable (dec (enc initial)) := by rw [dec_initial]; exact .start

/-! ## The first position of the family -/

/-- The kings on h1 and a8 and the waiting men. The squares next to the kings are empty. -/
def start (K : List Tok) (U : Nat) (z : Sq) : Option Piece :=
  if z == 7 then some ⟨.white, .king⟩
  else if z == 56 then some ⟨.black, .king⟩
  else cont K U z

def startOK (T : Tmp) (K : List Tok) (l : List Sq) (U : Nat) : Bool :=
  (allSq.all fun s => (!T.sq s || (start K U s == none && !T.av s)) &&
    (!T.av s || start K U s != some ⟨.black, .rook⟩)) &&
  (l.all fun z => z != 7 && z != 56) &&
  [false, true].all fun u => [false, true].all fun v => [Color.white, Color.black].all fun c =>
    kingSafe (put (start K U) (T.w u) (T.b v)) c

/-- `n` and `n'` are the codes of an image of the first board, with both places of the white
tempo rook. -/
def imageOK (T : Tmp) (K : List Tok) (U : Nat) (g : Sym) (n n' : Nat) : Bool :=
  same (dec n) (g.pos ⟨put (start K U) T.a T.c, .white, noC, none⟩) &&
  same (dec n') (g.pos ⟨put (start K U) T.a' T.c, .white, noC, none⟩)

theorem start_inv {T : Tmp} (hT : T.ok = true) {K : List Tok} {l : List Sq} {U : Nat}
    (h : startOK T K l U = true)
    (hr : ∀ g : Sym, ∃ n n', imageOK T K U g n n' = true ∧ Reachable (dec n) ∧ Reachable (dec n')) :
    Inv (Box []) T K l U (start K U) := by
  simp only [startOK, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  simp only [List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq,
    bne_iff_ne] at h1 h2
  have hf : Free T (start K U) := by
    intro s hs
    exact ((h1 s (by simp [allSq])).1.resolve_left (by simp [hs])).1
  have hk : KS T (start K U) := by
    intro u v c
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h3
    cases u <;> cases v <;> cases c <;> simp only [h3]
  have hr1 : Rch ⟨put (start K U) (T.w false) (T.b false), .white, noC, none⟩ := by
    intro g
    obtain ⟨n, n', h4, h5, -⟩ := hr g
    simp only [imageOK, Bool.and_eq_true] at h4
    rw [eq_of_same h4.1] at h5; exact h5
  have hr2 : Rch ⟨put (start K U) (T.w true) (T.b false), .white, noC, none⟩ := by
    intro g
    obtain ⟨n, n', h4, -, h5⟩ := hr g
    simp only [imageOK, Bool.and_eq_true] at h4
    rw [eq_of_same h4.2] at h5; exact h5
  refine ⟨⟨rfl, rfl, fun z hz => by cases hz⟩, hf, fun z hz => ?_, R.of_two hT hk hf hr1 hr2, ?_⟩
  · have := h2 z hz
    simp [start, this.1, this.2]
  · intro z h4 _ _
    exact (h1 z (by simp [allSq])).2.resolve_left (by simp [h4])

/-- The images of a family. -/
theorem Many.image {n : Nat} {P : Position → Prop} (h : Many n P)
    (hP : ∀ p, P p → p.ep = none) (g : Sym) : Many n fun q => ∃ p, P p ∧ q = g.pos p := by
  obtain ⟨f, h1, h2⟩ := h
  refine ⟨fun i => g.pos (f i), fun i j e => h1 _ _ ?_, fun i => ⟨f i, h2 i, rfl⟩⟩
  have := congrArg g.pos e
  rwa [g.pos_pos _ (hP _ (h2 i)), g.pos_pos _ (hP _ (h2 j))] at this

/-- From the kernel checks to the lower bound: the certificate counts four families. -/
theorem lower_bound {T : Tmp} {K : List Tok} {l : List Sq} {U M : Nat} (h1 : T.ok = true)
    (h2 : Right (Box []) T K l (U + M <<< 32)) (h3 : startOK T K l U = true)
    (h4 : ∀ g : Sym, ∃ n n', imageOK T K U g n n' = true ∧ Reachable (dec n) ∧ Reachable (dec n'))
    (h6 : U < 2 ^ 32 ∧ M < 2 ^ 112) :
    ∃ g : Fin (4 * M) → {p : Position // Reachable p}, Function.Injective g := by
  have hI := start_inv h1 h3 h4
  have e : fld 144 (U + M <<< 32) 0 = U + M <<< 32 := by
    simp only [fld, Nat.mul_zero, Nat.shiftRight_zero, Nat.shiftLeft_eq]
    apply Nat.mod_eq_of_lt
    have := h6.1; have := h6.2
    simp only [Nat.reducePow] at *
    omega
  have e1 : (U + M <<< 32) % 2 ^ 32 = U := by
    rw [Nat.shiftLeft_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h6.1]
  have e2 : (U + M <<< 32) >>> 32 = M := by
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.add_mul_div_right _ _ (by decide),
      Nat.div_eq_of_lt h6.1, Nat.zero_add]
  have hM := h2 0 (start K U) (by rw [e, e1]; exact hI)
  rw [e, e2] at hM
  have hM : Many M (Fine T) := hM.mono (Nat.le_refl _) fun _ h => h.1
  have hav : ∀ u, T.sq (Sym.sq ⟨true, true⟩ (T.w u)) = false ∧
      T.av (Sym.sq ⟨true, true⟩ (T.w u)) = true := by
    intro u
    have hv : T.av (Sym.sq ⟨true, true⟩ (T.w u)) = true := by
      have := (T.w u).isLt
      cases u <;> simp only [Tmp.av, Tmp.w, Sym.sq, Sym.ra, Sym.fi, ite_true, ite_false,
        Bool.false_eq_true, Bool.or_eq_true, beq_iff_eq] <;> omega
    refine ⟨?_, hv⟩
    simp only [startOK, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
      Bool.not_eq_true'] at h3
    have := (h3.1.1 (Sym.sq ⟨true, true⟩ (T.w u)) (by simp [allSq])).1
    rcases this with h | h
    · exact h
    · rw [hv] at h; cases h.2
  -- a family and its image under the rotation with exchange of the colours
  have d1 : ∀ p q, Fine T p → Fine T q → p = Sym.pos ⟨true, true⟩ q → False := by
    rintro p q ⟨-, -, hp, -⟩ ⟨-, -, -, ⟨u, hu⟩, -⟩ rfl
    refine hp _ (hav u).2 (hav u).1 ?_
    show Sym.brd _ q.board _ = _
    rw [Sym.brd_sq, hu]; rfl
  have king : ∀ q, Fine T q → ∀ g : Sym, g.f ≠ g.r → (g.pos q).board 7 ≠ some ⟨.white, .king⟩ := by
    rintro q ⟨-, -, -, -, -, hw, hb, -⟩ ⟨f, r⟩ hg h
    have h := Sym.brd_some _ h
    cases f <;> cases r <;> simp only [ne_eq, not_true_eq_false] at hg
    · have := hb _ h; revert this; decide
    · have := hw _ h; revert this; decide
  have comp : ∀ q : Position, q.ep = none → Sym.pos ⟨true, false⟩ (Sym.pos ⟨true, true⟩ q) =
      Sym.pos ⟨false, true⟩ q := by
    intro q hq
    cases q; simp only at hq; subst hq
    simp only [Sym.pos, Option.map_none, Position.mk.injEq, and_true]
    refine ⟨?_, rfl⟩
    funext z
    have e : Sym.sq ⟨true, true⟩ (Sym.sq ⟨true, false⟩ z) = Sym.sq ⟨false, true⟩ z := by
      apply Fin.ext
      have := z.isLt
      simp only [Sym.sq, Sym.ra, Sym.fi, ite_true, ite_false, Bool.false_eq_true]
      omega
    simp only [Sym.brd, e, Option.map_map]
    rfl
  have idp : ∀ q : Position, q.ep = none → Sym.pos ⟨false, false⟩ q = q := by
    intro q hq
    cases q; simp only at hq; subst hq
    simp only [Sym.pos, Option.map_none, Position.mk.injEq, and_true]
    refine ⟨?_, rfl⟩
    funext z
    have e : Sym.sq ⟨false, false⟩ z = z := by
      apply Fin.ext
      simp only [Sym.sq, Sym.ra, Sym.fi, ite_false, Bool.false_eq_true]
      omega
    have e' : Sym.man ⟨false, false⟩ = id := rfl
    simp only [Sym.brd, e, e', Option.map_id, id]
  have he : ∀ p, Fine T p → p.ep = none := fun p h => h.2.1
  -- two families with the white king on h1
  let P2 : Position → Prop := fun p => Fine T p ∨ ∃ q, Fine T q ∧ p = Sym.pos ⟨true, true⟩ q
  have hP2 : ∀ p, P2 p → p.ep = none := by
    rintro p (h | ⟨q, h, rfl⟩)
    · exact he p h
    · simp [Sym.pos, he q h]
  have m2 : Many (M + M) P2 := hM.add (hM.image he ⟨true, true⟩)
    (fun p h1 ⟨q, h2, e⟩ => d1 p q h1 h2 e) (fun _ => .inl) (fun _ => .inr)
  have m4 : Many ((M + M) + (M + M)) Reachable := by
    refine m2.add (m2.image hP2 ⟨true, false⟩) ?_ ?_ ?_
    · rintro p h ⟨q, h', rfl⟩
      have h7 : (Sym.pos ⟨true, false⟩ q).board 7 = some ⟨.white, .king⟩ := by
        generalize Sym.pos ⟨true, false⟩ q = p at h
        rcases h with h | ⟨q', h, rfl⟩
        · exact h.2.2.2.2.1
        · have h56 : q'.board 56 = some ⟨.black, .king⟩ := h.2.2.2.2.2.2.2
          show Sym.brd _ q'.board 7 = _
          have : Sym.sq ⟨true, true⟩ 7 = 56 := by decide
          simp only [Sym.brd, this, h56]; rfl
      rcases h' with h' | ⟨q', h', rfl⟩
      · exact king q h' ⟨true, false⟩ (by decide) h7
      · rw [comp q' (he q' h')] at h7
        exact king q' h' ⟨false, true⟩ (by decide) h7
    · rintro p (h | ⟨q, h, rfl⟩)
      · have := h.1 ⟨false, false⟩
        rwa [idp p (he p h)] at this
      · exact h.1 ⟨true, true⟩
    · rintro p ⟨q, h | ⟨q', h, rfl⟩, rfl⟩
      · exact h.1 ⟨true, false⟩
      · rw [comp q' (he q' h)]; exact h.1 ⟨false, true⟩
  rw [show 4 * M = (M + M) + (M + M) by omega]
  obtain ⟨g, g1, g2⟩ := m4
  exact ⟨fun i => ⟨g i, g2 i⟩, fun i j e => g1 i j (congrArg Subtype.val e)⟩

end Chess.Low
