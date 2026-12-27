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

def startOK (T : Tmp) (K : List Tok) (l : List Sq) (U n n' : Nat) : Bool :=
  (allSq.all fun s => !T.sq s || start K U s == none) &&
  (l.all fun z => z != 7 && z != 56) &&
  ([false, true].all fun u => [false, true].all fun v => [Color.white, Color.black].all fun c =>
    kingSafe (put (start K U) (T.w u) (T.b v)) c) &&
  same (dec n) ⟨put (start K U) T.a T.c, .white, noC, none⟩ &&
  same (dec n') ⟨put (start K U) T.a' T.c, .white, noC, none⟩

theorem start_inv {T : Tmp} (hT : T.ok = true) {K : List Tok} {l : List Sq} {U n n' : Nat}
    (h : startOK T K l U n n' = true) (hr : Reachable (dec n)) (hr' : Reachable (dec n')) :
    Inv (Box []) T K l U (start K U) := by
  simp only [startOK, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  simp only [List.all_eq_true] at h1 h2
  have hf : Free T (start K U) := by
    intro s hs
    have := h1 s (by simp [allSq])
    simpa [hs] using this
  have hk : KS T (start K U) := by
    intro u v c
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h3
    cases u <;> cases v <;> cases c <;> simp only [h3]
  rw [eq_of_same h4] at hr
  rw [eq_of_same h5] at hr'
  refine ⟨⟨rfl, rfl, fun z hz => by cases hz⟩, hf, fun z hz => ?_, R.of_two hT hk hf hr hr'⟩
  have := h2 z hz
  simp only [Bool.and_eq_true, bne_iff_ne] at this
  simp [start, this.1, this.2]

/-- From the kernel checks to the lower bound. -/
theorem lower_bound {T : Tmp} {K : List Tok} {l : List Sq} {U n n' M : Nat} (h1 : T.ok = true)
    (h2 : Right (Box []) T K l (U + M <<< 32)) (h3 : Reachable (dec n)) (h4 : Reachable (dec n'))
    (h5 : startOK T K l U n n' = true) (h6 : U < 2 ^ 32 ∧ M < 2 ^ 112) :
    ∃ g : Fin M → {p : Position // Reachable p}, Function.Injective g := by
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
  have := h2 0 (start K U) (by rw [e, e1]; exact start_inv h1 h5 h3 h4)
  rw [e, e2] at this
  obtain ⟨g, g1, g2⟩ := this
  exact ⟨fun i => ⟨g i, (g2 i).1⟩, fun i j e => g1 i j (congrArg Subtype.val e)⟩

end Chess.Low
