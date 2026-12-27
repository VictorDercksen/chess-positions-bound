import ChessBound.LowCert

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
def play : List Move → Nat → Nat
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

/-- The kings, the men next to them (White: bishops g1, g2, knight h2; Black: bishops a7, b7,
knight b8) and the stock. -/
def start (S : List Src) (s : Sq) : Option Piece :=
  match s.val with
  | 7 => some ⟨.white, .king⟩
  | 6 => some ⟨.white, .bishop⟩
  | 14 => some ⟨.white, .bishop⟩
  | 15 => some ⟨.white, .knight⟩
  | 56 => some ⟨.black, .king⟩
  | 48 => some ⟨.black, .bishop⟩
  | 49 => some ⟨.black, .bishop⟩
  | 57 => some ⟨.black, .knight⟩
  | _ => cont S 0 s

def startOK (T : Tmp) (S : List Src) (L : List Ent) (n : Nat) : Bool :=
  (allSq.all fun s => match start S s with
    | some ⟨c, k⟩ => s == 7 || s == 56 || nk c k s
    | none => true) &&
  (allSq.all fun s => !T.sq s || start S s == none) &&
  (L.all fun e => start S e.t == cont S 0 e.t) &&
  ([(T.a, T.c), (T.a, T.c'), (T.a', T.c), (T.a', T.c')].any fun x =>
    [Color.white, Color.black].any fun t => same (dec n) ⟨put (start S) x.1 x.2, t, noC, none⟩)

theorem start_inv {T : Tmp} {S : List Src} {L : List Ent} {n : Nat}
    (h : startOK T S L n = true) (hr : Reachable (dec n)) : Inv T S L 0 (start S) := by
  simp only [startOK, Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, ⟨x, y⟩, hx, t, -, h4⟩ := h
  refine ⟨⟨rfl, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, rfl, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ?_⟩, ?_, ?_, ?_⟩
  · intro s c k hs h7 h8
    have := h1 s (by simp [allSq])
    rw [hs] at this
    simpa [h7, h8] using this
  · intro s hs
    have := h2 s (by simp [allSq])
    simpa [hs] using this
  · intro e he
    simpa using h3 e he
  · rw [eq_of_same h4] at hr
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hx
    refine ⟨x, y, t, ?_, ?_, hr⟩
    · rcases hx with h | h | h | h <;> simp [h.1]
    · rcases hx with h | h | h | h <;> simp [h.2]

/-- From the kernel checks to the lower bound. -/
theorem lower_bound {T : Tmp} {S : List Src} {L : List Ent} {Q n M : Nat}
    (h1 : T.ok = true) (h2 : stockOK T S = true) (h3 : stateOK Q S = true)
    (h4 : certOK T S L = true) (h5 : Reachable (dec n))
    (h6 : startOK T S L n = true) (h7 : (M ≤ rd (count Q S L) 0 ∧ 0 < Q)) :
    ∃ g : Fin M → {p : Position // Reachable p}, Function.Injective g := by
  have hI := start_inv h6 h5
  obtain ⟨g, g1, g2⟩ := (main_count h1 h2 h3 L h4 0 _ h7.2 hI).mono h7.1 fun _ h => h
  exact ⟨fun i => ⟨g i, (g2 i).1⟩, fun i j e => g1 i j (congrArg Subtype.val e)⟩

end Chess.Low
