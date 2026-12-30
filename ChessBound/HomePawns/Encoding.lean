import ChessBound.HomePawns.Pairs
import ChessBound.HomePawns.Rooks

/-! Canonical keys. The digits and pair indices follow rank.cpp. -/
namespace Chess.HomePawns

structure Key where
  r : RookId
  w : PairId
  b : PairId
  deriving DecidableEq

def encode (p : Position) : Key := ⟨rookId p, pairId p.board .white, pairId p.board .black⟩

def covers (j : PairId) (s : Sq) : Bool := s == (squares j).1 || s == (squares j).2

def Key.board (z : Key) : Board := fun s =>
  if covers z.w s then some ⟨.white,.knight⟩
  else if covers z.b s then some ⟨.black,.knight⟩
  else if s = place z.r (wing s) then some (rook (wing s))
  else wall s

def decode (z : Key) : Position :=
  ⟨z.board, if darkCount z.board % 2 = 0 then .white else .black, rights z.r, none⟩

/-- Exclude overlaps between the two pairs and between a pair and a rook.
The pairs themselves are strictly ordered and the four wings are disjoint. -/
structure Clear (z : Key) : Prop where
  apart : ∀ s, covers z.w s → covers z.b s → False
  white : ∀ i, covers z.w (place z.r i) = false
  black : ∀ i, covers z.b (place z.r i) = false

theorem covers_read {p : Position} (hp : Reachable p) (h : Dense p) (c : Color) (s : Sq) :
    covers (pairId p.board c) s = true ↔ p.board s = some ⟨c,.knight⟩ := by
  rw [← mem_horses, pair_roundtrip hp h c]
  simp [covers]

theorem clear_encode {p : Position} (hp : Reachable p) (h : Dense p) :
    Clear (encode p) := by
  constructor
  · intro s w b
    have x := (covers_read hp h .white s).mp w
    have y := (covers_read hp h .black s).mp b
    rw [x] at y; contradiction
  · intro i
    exact Bool.eq_false_iff.mpr fun e => by
      have x := (covers_read hp h .white _).mp e
      simp [encode, at_rook hp h, rook] at x
  · intro i
    exact Bool.eq_false_iff.mpr fun e => by
      have x := (covers_read hp h .black _).mp e
      simp [encode, at_rook hp h, rook] at x

theorem board_read {p : Position} (hp : Reachable p) (h : Dense p) :
    (encode p).board = p.board := by
  have hb := layout hp h
  funext s
  change (Key.board ⟨rookId p, pairId p.board .white, pairId p.board .black⟩ s) = p.board s
  simp only [Key.board, covers_read hp h]
  split
  · exact Eq.symm (by assumption)
  split
  · exact Eq.symm (by assumption)
  rename_i nw nb
  by_cases nr : s = place (rookId p) (wing s)
  · rw [ite_eq_left nr]
    exact ((congrArg p.board nr).trans (at_rook hp h _)).symm
  rw [ite_eq_right nr]
  cases hw : wall s with
  | some a => exact (hb.fixed _ _ hw).symm
  | none =>
    cases b : p.board s with
    | none => rfl
    | some a =>
      obtain ⟨c,k⟩ := a
      have mob := hb.free s _ hw b
      simp only [mobile, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at mob
      rcases mob with rfl | ⟨rfl, slotS⟩
      · cases c <;> contradiction
      obtain ⟨here, side⟩ := slot_wing c s slotS
      have atWing : onWing (wing s) s (p.board s) = true := by
        simp [onWing, b, rook, side, here]
      exact False.elim (nr (((rook_square hp h _ _).mp atWing).trans (place_read hp _).symm))

/-- Decoding loses neither the turn nor any individual castling right. -/
theorem decode_encode {p : Position} (hp : Reachable p) (h : Dense p) :
    decode (encode p) = p := by
  have turn : (if darkCount p.board % 2 = 0 then Color.white else .black) = p.turn := by
    rw [parity hp h]
    cases p.turn <;> rfl
  unfold decode
  rw [board_read hp h, turn, show rights (encode p).r = p.castling from rights_read p,
    ← no_ep hp h.2]


private theorem read_pair {b : Board} {c : Color} {j : PairId}
    (h : ∀ s, b s = some ⟨c,.knight⟩ ↔ covers j s = true) : pairId b c = j := by
  let x := (squares j).1
  let y := (squares j).2
  have asc : (horses b c).Pairwise (· < ·) := (List.pairwise_lt_finRange 64).filter _
  have xy : x < y := (pair_spec j).2.2
  have asc' : [x,y].Pairwise (· < ·) := by simp [xy]
  have list : horses b c = [x,y] := by
    refine List.Perm.eq_of_pairwise (le := fun a b : Sq => a < b) (fun a _ _ _ lt gt => False.elim ((Fin.lt_irrefl a) (Fin.lt_trans lt gt))) asc asc' ?_
    apply (List.perm_ext_iff_of_nodup (asc.imp (fun ha => Fin.ne_of_lt ha))
      (asc'.imp (fun ha => Fin.ne_of_lt ha))).mpr
    intro s
    simp [mem_horses, h, covers, x, y]
  exact squares_inj (pair_of list ((mem_pairs x y).mpr (pair_spec j)))

theorem Clear.pairs {z : Key} (hz : Clear z) :
    pairId z.board .white = z.w ∧ pairId z.board .black = z.b := by
  have nw (s : Sq) (c : Color) : wall s ≠ some ⟨c,.knight⟩ := by
    have test : ∀ a : Color, ∀ x : Sq, wall x ≠ some ⟨a,.knight⟩ := by
      intro a; cases a <;> decide +kernel
    exact test c s
  have rest (s : Sq) (c : Color) :
      (if s = place z.r (wing s) then some (rook (wing s)) else wall s) ≠
        some ⟨c,.knight⟩ := by
    split
    · simp [rook]
    · exact nw s c
  constructor
  · apply read_pair
    intro s
    cases a : covers z.w s <;> cases b : covers z.b s <;>
      simp [Key.board, a, b, rest]
  · apply read_pair
    intro s
    by_cases w : covers z.w s = true
    · simp [Key.board, w, Bool.eq_false_iff.mpr (hz.apart s w)]
    cases b : covers z.b s <;> simp [Key.board, w, b, rest]

theorem Clear.rooks {z : Key} (hz : Clear z) : rookId (decode z) = z.r := by
  have loc (i : Wing) : z.board (corner i) = some (rook i) ↔ digit z.r i ≠ 2 := by
    have wing_corner : ∀ j, wing (corner j) = j := by decide
    have corner_empty : ∀ j, wall (corner j) = none := by decide +kernel
    have diff : ∀ j, corner j ≠ inner j := by decide
    by_cases eq : digit z.r i = 2
    · cases w : covers z.w (corner i) <;> cases b : covers z.b (corner i) <;>
        simp [Key.board, w, b, wing_corner, place, eq, diff, corner_empty, rook]
    · have floor : place z.r i = corner i := by simp [place, eq]
      have w := hz.white i
      have b := hz.black i
      rw [floor] at w b
      simp [Key.board, w, b, wing_corner, floor, eq]
  have bits : ∀ r : RookId, ∀ i : Wing, right (rights r) i = (digit r i == 0) := by
    decide +kernel
  have read (i : Wing) : readDigit (decode z) i = digit z.r i := by
    change (if right (rights z.r) i then (0 : Digit)
      else if z.board (corner i) = some (rook i) then 1 else 2) = _
    rw [bits]
    have trits : ∀ d : Digit, d = 0 ∨ d = 1 ∨ d = 2 := by decide
    rcases trits (digit z.r i) with e|e|e <;> simp [loc, e]
  unfold rookId
  rw [read,read,read,read,pack_digit]

/-- Even for an unreachable clear key, decoding and reading back is lossless. -/
theorem encode_decode {z : Key} (hz : Clear z) : encode (decode z) = z := by
  change Key.mk (rookId (decode z)) (pairId z.board .white) (pairId z.board .black) = z
  rw [hz.rooks, hz.pairs.1, hz.pairs.2]

end Chess.HomePawns
