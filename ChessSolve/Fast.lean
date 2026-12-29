import ChessSolve.Cert

/-! # Faster code for the rules, proved equal

The compiler may replace a function by another one if they are proved equal (`csimp`). The definitions of the rules do not
change, and neither do the theorems. -/

namespace Chess

/-! ## Tables -/

def tab {α : Type} (f : Sq → α) : Array α := Array.ofFn f

theorem tab_get {α : Type} (f : Sq → α) (s : Sq) : (tab f)[s.val]'(by simp [tab]) = f s := by simp [tab]

def shiftList (ds : List (Int × Int)) (s : Sq) : List Sq := ds.filterMap (shift s)
def rayList (ds : List (Int × Int)) (s : Sq) : List (List Sq) := ds.map (ray s)

def knightT : Array (List Sq) := tab (shiftList knightDirs)
def kingT : Array (List Sq) := tab (shiftList kingDirs)
def wpawnT : Array (List Sq) := tab (shiftList [(1, -fwd .white), (-1, -fwd .white)])
def bpawnT : Array (List Sq) := tab (shiftList [(1, -fwd .black), (-1, -fwd .black)])
def rookT : Array (List (List Sq)) := tab (rayList rookDirs)
def bishopT : Array (List (List Sq)) := tab (rayList bishopDirs)

theorem any_shift (ds : List (Int × Int)) (t : Sq) (g : Sq → Bool) :
    (ds.any fun d => (shift t d).any g) = (shiftList ds t).any g := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.any_cons, shiftList, List.filterMap_cons] at ih ⊢
    cases shift t d with
    | none => simpa using ih
    | some x => simp [ih]

/-- First man on a list of squares, tested directly. -/
def hits (b : Board) (c : Color) (k : Kind) : List Sq → Bool
  | [] => false
  | s :: l => match b s with
    | none => hits b c k l
    | some q => q.color == c && (q.kind == k || q.kind == .queen)

theorem hits_eq (b : Board) (c : Color) (k : Kind) (l : List Sq) :
    hits b c k l = (firstMan b l == some ⟨c, k⟩ || firstMan b l == some ⟨c, .queen⟩) := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    simp only [hits, firstMan, List.findSome?_cons] at ih ⊢
    cases b s with
    | none => simpa using ih
    | some q =>
      obtain ⟨c', k'⟩ := q
      cases c <;> cases c' <;> cases k <;> cases k' <;> rfl

def isMan (b : Board) (c : Color) (k : Kind) (s : Sq) : Bool :=
  match b s with
  | none => false
  | some q => q.color == c && q.kind == k

theorem isMan_eq (b : Board) (c : Color) (k : Kind) (s : Sq) : isMan b c k s = (b s == some ⟨c, k⟩) := by
  simp only [isMan]
  cases b s with
  | none => rfl
  | some q => obtain ⟨c', k'⟩ := q; cases c <;> cases c' <;> cases k <;> cases k' <;> rfl

def pawnHit (b : Board) (c : Color) (t : Sq) : Bool :=
  match c with
  | .white => (wpawnT[t.val]'(by simp [wpawnT, tab])).any (isMan b .white .pawn)
  | .black => (bpawnT[t.val]'(by simp [bpawnT, tab])).any (isMan b .black .pawn)

theorem pawnHit_eq (b : Board) (c : Color) (t : Sq) :
    pawnHit b c t = (shiftList [(1, -fwd c), (-1, -fwd c)] t).any fun s => b s == some ⟨c, .pawn⟩ := by
  have e : isMan b c .pawn = fun s => b s == some ⟨c, .pawn⟩ := funext fun s => isMan_eq b c .pawn s
  cases c <;> simp only [pawnHit, wpawnT, bpawnT, tab_get, e]

def attackedFast (b : Board) (c : Color) (t : Sq) : Bool :=
  (knightT[t.val]'(by simp [knightT, tab])).any (isMan b c .knight) ||
  (kingT[t.val]'(by simp [kingT, tab])).any (isMan b c .king) || pawnHit b c t ||
  (rookT[t.val]'(by simp [rookT, tab])).any (hits b c .rook) ||
  (bishopT[t.val]'(by simp [bishopT, tab])).any (hits b c .bishop)

@[csimp] theorem attacked_eq : @attacked = @attackedFast := by
  funext b c t
  have e : ∀ k, isMan b c k = fun s => b s == some ⟨c, k⟩ := fun k => funext fun s => isMan_eq b c k s
  have h : ∀ k, hits b c k = fun l => (firstMan b l == some ⟨c, k⟩ || firstMan b l == some ⟨c, .queen⟩) :=
    fun k => funext fun l => hits_eq b c k l
  simp only [attackedFast, pawnHit_eq, knightT, kingT, rookT, bishopT, tab_get, e, h, rayList, List.any_map]
  simp only [attacked, any_shift]
  rfl

/-- Rays from a table. -/
def rayT : Array (List (List Sq)) := tab (rayList kingDirs)

/-! ## The squares a man can go to -/

/-- The squares met on a ray up to and including the first man. -/
def walk (b : Board) : List Sq → List Sq
  | [] => []
  | s :: l => s :: match b s with
    | none => walk b l
    | some _ => []

theorem mem_walk {b : Board} {d : Sq} : ∀ {l : List Sq}, l.contains d = true →
    ((l.takeWhile (· != d)).all fun s => b s == none) = true → d ∈ walk b l
  | [], h, _ => by simp at h
  | s :: l, h, h2 => by
    by_cases e : s = d
    · subst e; simp [walk]
    · have hd : l.contains d = true := by
        simp only [List.contains_cons, Bool.or_eq_true, beq_iff_eq] at h
        rcases h with h | h
        · exact absurd h.symm e
        · exact h
      have ne : (s != d) = true := by simpa using e
      simp only [List.takeWhile_cons, ne, ite_true, List.all_cons, Bool.and_eq_true, beq_iff_eq] at h2
      simp only [walk, h2.1, List.mem_cons]
      exact .inr (mem_walk hd h2.2)

theorem mem_slide {b : Board} {ds : List (Int × Int)} {s d : Sq} (h : slideOk b ds s d = true) :
    d ∈ (rayList ds s).flatMap (walk b) := by
  obtain ⟨e, he, h1⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true] at h1
  exact List.mem_flatMap.2 ⟨ray s e, List.mem_map.2 ⟨e, he, rfl⟩, mem_walk h1.1 h1.2⟩

theorem walk_mem {b : Board} {d : Sq} : ∀ {l : List Sq}, d ∈ walk b l →
    l.contains d = true ∧ ((l.takeWhile (· != d)).all fun s => b s == none) = true
  | [], h => by simp [walk] at h
  | s :: l, h => by
    by_cases e : s = d
    · subst e; simp
    · have ne : (s != d) = true := by simpa using e
      simp only [walk, List.mem_cons] at h
      rcases h with h | h
      · exact absurd h.symm e
      · cases hb : b s with
        | some q => rw [hb] at h; simp at h
        | none =>
          rw [hb] at h
          have ih := walk_mem h
          refine ⟨by simp only [List.contains_cons, ih.1, Bool.or_true], ?_⟩
          simp only [List.takeWhile_cons, ne, ite_true, List.all_cons, hb, beq_self_eq_true, Bool.true_and]
          exact ih.2

theorem slide_mem {b : Board} {ds : List (Int × Int)} {s d : Sq}
    (h : d ∈ (rayList ds s).flatMap (walk b)) : slideOk b ds s d = true := by
  obtain ⟨r, hr, h1⟩ := List.mem_flatMap.1 h
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hr
  have := walk_mem h1
  exact List.any_eq_true.2 ⟨e, he, by simp only [this.1, this.2, Bool.and_self]⟩

/-- Is `d` on one of the rays, with only empty squares before it? -/
def onWalk (b : Board) (d : Sq) : List Sq → Bool
  | [] => false
  | s :: l => s == d || (match b s with | none => onWalk b d l | some _ => false)

theorem onWalk_iff {b : Board} {d : Sq} : ∀ {l : List Sq}, onWalk b d l = true ↔ d ∈ walk b l
  | [] => by simp [onWalk, walk]
  | s :: l => by
    simp only [onWalk, walk, Bool.or_eq_true, beq_iff_eq, List.mem_cons]
    cases b s with
    | none => exact or_congr eq_comm (onWalk_iff (l := l))
    | some q => simp only [List.not_mem_nil, or_false, Bool.false_eq_true]; exact eq_comm

theorem slide_eq (b : Board) (ds : List (Int × Int)) (s d : Sq) :
    slideOk b ds s d = (rayList ds s).any (onWalk b d) := by
  rw [Bool.eq_iff_iff]
  constructor
  · intro h
    obtain ⟨r, hr, h1⟩ := List.mem_flatMap.1 (mem_slide h)
    exact List.any_eq_true.2 ⟨r, hr, onWalk_iff.2 h1⟩
  · intro h
    obtain ⟨r, hr, h1⟩ := List.any_eq_true.1 h
    exact slide_mem (List.mem_flatMap.2 ⟨r, hr, onWalk_iff.1 h1⟩)

theorem anyShift_eq (ds : List (Int × Int)) (s d : Sq) :
    (ds.any fun e => shift s e == some d) = (shiftList ds s).contains d := by
  induction ds with
  | nil => rfl
  | cons e ds ih =>
    simp only [List.any_cons, shiftList, List.filterMap_cons] at ih ⊢
    cases h : shift s e with
    | none => simpa using ih
    | some x =>
      simp only [List.contains_cons, ih]
      congr 1
      rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, Option.some.injEq]; exact eq_comm

def pseudoFast (p : Position) (m : Move) : Bool :=
  match p.board m.src with
  | none => false
  | some ⟨c, k⟩ =>
    c == p.turn && (match p.board m.dst with | none => true | some q => !(q.color == c)) &&
    match k with
    | .pawn => pawnOk p m
    | .knight => m.promo == none && (knightT[m.src.val]'(by simp [knightT, tab])).contains m.dst
    | .bishop => m.promo == none && (bishopT[m.src.val]'(by simp [bishopT, tab])).any (onWalk p.board m.dst)
    | .rook => m.promo == none && (rookT[m.src.val]'(by simp [rookT, tab])).any (onWalk p.board m.dst)
    | .queen => m.promo == none && (rayT[m.src.val]'(by simp [rayT, tab])).any (onWalk p.board m.dst)
    | .king => m.promo == none && ((kingT[m.src.val]'(by simp [kingT, tab])).contains m.dst || isCastle p m)

@[csimp] theorem pseudo_eq : @pseudoLegal = @pseudoFast := by
  funext p m
  simp only [pseudoLegal, pseudoFast]
  cases p.board m.src with
  | none => rfl
  | some q =>
    obtain ⟨c, k⟩ := q
    have h : (!((p.board m.dst).any fun q => q.color == c)) =
        (match p.board m.dst with | none => true | some q => !(q.color == c)) := by
      cases p.board m.dst <;> rfl
    simp only [h]
    cases k <;>
      simp only [knightT, kingT, bishopT, rookT, rayT, tab_get, slide_eq, anyShift_eq]

def nearT (k : Kind) : Array (List Sq) := tab fun s => allSq.filter (reach k s)
def nearPawn : Array (List Sq) := nearT .pawn
def nearKnight : Array (List Sq) := nearT .knight
def nearKing : Array (List Sq) := nearT .king

/-- Squares that contain every square a legal move of the man can reach. -/
def dests (b : Board) (k : Kind) (s : Sq) : List Sq :=
  match k with
  | .pawn => nearPawn[s.val]'(by simp [nearPawn, nearT, tab])
  | .knight => nearKnight[s.val]'(by simp [nearKnight, nearT, tab])
  | .king => nearKing[s.val]'(by simp [nearKing, nearT, tab])
  | .bishop => (bishopT[s.val]'(by simp [bishopT, tab])).flatMap (walk b)
  | .rook => (rookT[s.val]'(by simp [rookT, tab])).flatMap (walk b)
  | .queen => (rayT[s.val]'(by simp [rayT, tab])).flatMap (walk b)

theorem legal_dests {p m} (h : legal p m = true) :
    ∃ q, p.board m.src = some q ∧ q.color = p.turn ∧ m.dst ∈ dests p.board q.kind m.src ∧
      (m.promo = none ∨ (q.kind = .pawn ∧ rank m.dst = lastRank p.turn)) := by
  obtain ⟨q, hb, hc, hr⟩ := legal_reach h
  refine ⟨q, hb, hc, ?_⟩
  obtain ⟨c, k⟩ := q
  simp only [legal, Bool.and_eq_true] at h
  have h := h.1
  simp only [pseudoLegal, hb, Bool.and_eq_true] at h
  have h2 := h.2
  have near : ∀ k, reach k m.src m.dst = true → m.dst ∈ allSq.filter (reach k m.src) := fun k h =>
    List.mem_filter.2 ⟨List.mem_finRange _, h⟩
  cases k with
  | pawn =>
    refine ⟨by simpa only [dests, nearPawn, nearT, tab_get] using near _ hr, ?_⟩
    simp only [pawnOk, Bool.and_eq_true] at h2
    by_cases hl : rank m.dst = lastRank p.turn
    · exact .inr ⟨rfl, hl⟩
    · have := h2.1; simp [hl] at this; exact .inl this
  | knight =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h2
    exact ⟨by simpa only [dests, nearKnight, nearT, tab_get] using near _ hr, .inl h2.1⟩
  | king =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h2
    exact ⟨by simpa only [dests, nearKing, nearT, tab_get] using near _ hr, .inl h2.1⟩
  | bishop =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h2
    exact ⟨by simpa only [dests, bishopT, tab_get] using mem_slide h2.2, .inl h2.1⟩
  | rook =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h2
    exact ⟨by simpa only [dests, rookT, tab_get] using mem_slide h2.2, .inl h2.1⟩
  | queen =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h2
    exact ⟨by simpa only [dests, rayT, tab_get] using mem_slide h2.2, .inl h2.1⟩

/-- Test all moves of the side to move, using `dests`. -/
def allMovesOk (p : Position) (f : Move → Bool) : Bool :=
  allSq.all fun s =>
    match p.board s with
    | none => true
    | some q => !(q.color == p.turn) || (dests p.board q.kind s).all fun d =>
        (!legal p ⟨s, d, none⟩ || f ⟨s, d, none⟩) &&
        (!(q.kind == .pawn && rank d == lastRank p.turn) ||
          allKinds.all fun k => !legal p ⟨s, d, k⟩ || f ⟨s, d, k⟩)

theorem allMovesOk_spec {p f} (h : allMovesOk p f = true) (m : Move) (hl : legal p m = true) : f m = true := by
  obtain ⟨q, hb, hc, hd, hk⟩ := legal_dests hl
  have hs := List.all_eq_true.1 h m.src (List.mem_finRange _)
  simp only [hb, hc, beq_self_eq_true, Bool.not_true, Bool.false_or] at hs
  have h2 := List.all_eq_true.1 hs m.dst hd
  simp only [Bool.and_eq_true] at h2
  obtain ⟨s, d, k⟩ := m
  rcases hk with hk | ⟨h3, h4⟩
  · simp only at hk; subst hk
    have := h2.1; rw [hl] at this; simpa using this
  · have h5 := h2.2
    simp only at h3 h4
    simp only [h3, h4, beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_or] at h5
    have := List.all_eq_true.1 h5 k (mem_allKinds _)
    rw [hl] at this; simpa using this

end Chess
