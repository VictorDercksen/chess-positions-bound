import ChessSolve.Fast

/-! # Positions stored in an array

Every operation is proved equal to the one in the rules. -/

namespace Chess

abbrev Arr := Vector (Option Piece) 64

/-- The board stored in an array. -/
@[inline] def Arr.board (v : Arr) : Board := fun s => v[s.val]

theorem Arr.board_ofFn (b : Board) : Arr.board (Vector.ofFn b) = b := by
  funext s; simp [Arr.board]

structure FPos where
  arr : Arr
  turn : Color
  castling : Castling
  ep : Option Sq

def FPos.pos (p : FPos) : Position := ⟨p.arr.board, p.turn, p.castling, p.ep⟩
def FPos.of (p : Position) : FPos := ⟨Vector.ofFn p.board, p.turn, p.castling, p.ep⟩

theorem FPos.pos_of (p : Position) : (FPos.of p).pos = p := by
  simp only [FPos.pos, FPos.of, Arr.board_ofFn]

/-! ## Attacks -/

def manV (v : Arr) (c : Color) (k : Kind) : List Sq → Bool
  | [] => false
  | s :: l => (match v[s.val] with
    | none => false
    | some q => q.color == c && q.kind == k) || manV v c k l

theorem manV_eq (v : Arr) (c : Color) (k : Kind) (l : List Sq) : manV v c k l = l.any (isMan v.board c k) := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    simp only [manV, ih, List.any_cons, isMan, Arr.board]
    cases v[s.val] <;> rfl

def hitsV (v : Arr) (c : Color) (k : Kind) : List Sq → Bool
  | [] => false
  | s :: l => match v[s.val] with
    | none => hitsV v c k l
    | some q => q.color == c && (q.kind == k || q.kind == .queen)

theorem hitsV_eq (v : Arr) (c : Color) (k : Kind) (l : List Sq) : hitsV v c k l = hits v.board c k l := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    simp only [hitsV, hits, ih, Arr.board]
    cases v[s.val] <;> rfl

def raysV (v : Arr) (c : Color) (k : Kind) : List (List Sq) → Bool
  | [] => false
  | r :: l => hitsV v c k r || raysV v c k l

theorem raysV_eq (v : Arr) (c : Color) (k : Kind) (l : List (List Sq)) :
    raysV v c k l = l.any (hits v.board c k) := by
  induction l with
  | nil => rfl
  | cons s l ih => simp only [raysV, ih, hitsV_eq, List.any_cons]

def attackedV (v : Arr) (c : Color) (t : Sq) : Bool :=
  manV v c .knight (knightT[t.val]'(by simp [knightT, tab])) ||
  manV v c .king (kingT[t.val]'(by simp [kingT, tab])) ||
  (match c with
    | .white => manV v .white .pawn (wpawnT[t.val]'(by simp [wpawnT, tab]))
    | .black => manV v .black .pawn (bpawnT[t.val]'(by simp [bpawnT, tab]))) ||
  raysV v c .rook (rookT[t.val]'(by simp [rookT, tab])) ||
  raysV v c .bishop (bishopT[t.val]'(by simp [bishopT, tab]))

theorem attackedV_eq (v : Arr) (c : Color) (t : Sq) : attackedV v c t = attacked v.board c t := by
  rw [attacked_eq]
  cases c <;> simp only [attackedV, attackedFast, pawnHit, manV_eq, raysV_eq]

def safeV (v : Arr) (c : Color) : List Sq → Bool
  | [] => true
  | s :: l => (match v[s.val] with
    | none => true
    | some q => !(q.color == c && q.kind == .king) || !attackedV v c.opp s) && safeV v c l

theorem safeV_eq (v : Arr) (c : Color) (l : List Sq) :
    safeV v c l = l.all fun s => v.board s != some ⟨c, .king⟩ || !attacked v.board c.opp s := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    simp only [safeV, ih, List.all_cons, attackedV_eq]
    congr 1
    have e := isMan_eq v.board c .king s
    simp only [isMan, Arr.board] at e
    simp only [bne, Arr.board, ← e]
    cases v[s.val] <;> rfl

def kingSafeV (v : Arr) (c : Color) : Bool := safeV v c allSq

theorem kingSafeV_eq (v : Arr) (c : Color) : kingSafeV v c = kingSafe v.board c := safeV_eq v c allSq

/-! ## Moves -/

/-- En passant or castling: moves that change more than two squares. -/
def special (v : Arr) (q : Piece) (m : Move) : Bool :=
  (q.kind == .pawn && file m.src != file m.dst && v[m.dst.val] == none) ||
  (q.kind == .king && file m.src == 4 && (file m.dst == 6 || file m.dst == 2))

def moveV (p : FPos) (m : Move) : Arr :=
  match p.arr[m.src.val] with
  | none => p.arr
  | some q =>
    if special p.arr q m then Vector.ofFn (moveBoard p.pos m)
    else (p.arr.set m.src.val none).set m.dst.val
      (some (match m.promo with | some k => ⟨q.color, k⟩ | none => q))

theorem board_set (v : Arr) (s : Sq) (x : Option Piece) : Arr.board (v.set s.val x) = setSq v.board s x := by
  funext t
  simp only [Arr.board, setSq, Vector.getElem_set]
  by_cases h : t = s
  · subst h; simp
  · have : s.val ≠ t.val := fun e => h (Fin.ext e.symm)
    simp [h, this]

theorem moveV_eq (p : FPos) (m : Move) : (moveV p m).board = moveBoard p.pos m := by
  unfold moveV
  have hb : p.pos.board m.src = p.arr[m.src.val] := rfl
  have hd : p.pos.board m.dst = p.arr[m.dst.val] := rfl
  cases h : p.arr[m.src.val] with
  | none => simp only [moveBoard, hb, h]; rfl
  | some q =>
    simp only
    split
    · exact Arr.board_ofFn _
    · rename_i hs
      simp only [special, Bool.or_eq_true, not_or, Bool.not_eq_true] at hs
      have h2 : (q.kind == .king && file m.src == 4 && file m.dst == 6) = false := by
        have := hs.2; revert this
        cases (q.kind == Kind.king && file m.src == 4) <;> cases (file m.dst == 6) <;> simp
      have h3 : (q.kind == .king && file m.src == 4 && file m.dst == 2) = false := by
        have := hs.2; revert this
        cases (q.kind == Kind.king && file m.src == 4) <;> cases (file m.dst == 2) <;> simp
      simp only [moveBoard, hb, h, hd, hs.1, h2, h3, Bool.false_eq_true, ite_false, board_set]
      rfl

def legalV (p : FPos) (m : Move) : Bool := pseudoFast p.pos m && kingSafeV (moveV p m) p.turn

theorem legalV_eq (p : FPos) (m : Move) : legalV p m = legal p.pos m := by
  simp only [legalV, legal, kingSafeV_eq, moveV_eq, ← pseudo_eq]; rfl

def applyV (p : FPos) (m : Move) : FPos :=
  ⟨moveV p m, p.turn.opp, newCastling p.castling m, newEp p.pos m⟩

theorem applyV_eq (p : FPos) (m : Move) : (applyV p m).pos = apply p.pos m := by
  have h := moveV_eq p m
  simp only [FPos.pos] at h
  simp only [applyV, FPos.pos, apply, h]

/-- Test all moves of the side to move. -/
def allV (p : FPos) (f : Move → Bool) : Bool :=
  allSq.all fun s =>
    match p.arr[s.val] with
    | none => true
    | some q => !(q.color == p.turn) || (dests p.arr.board q.kind s).all fun d =>
        (f ⟨s, d, none⟩ || !legalV p ⟨s, d, none⟩) &&
        (!(q.kind == .pawn && rank d == lastRank p.turn) ||
          allKinds.all fun k => f ⟨s, d, k⟩ || !legalV p ⟨s, d, k⟩)

theorem allV_spec {p : FPos} {f} (h : allV p f = true) (m : Move) (hl : legal p.pos m = true) : f m = true := by
  refine allMovesOk_spec (p := p.pos) (f := f) ?_ m hl
  rw [← h]
  simp only [allMovesOk, allV, legalV_eq, Bool.or_comm (f _)]
  rfl

end Chess
