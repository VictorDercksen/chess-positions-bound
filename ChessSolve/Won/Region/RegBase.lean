import ChessBound.LowSym

/-!
# Quiet moves with two tempo men, and boards that are known in part

General tools for the second lower bound. Nothing here depends on the squares of the kings,
on the number of men or on the squares of the tempo men.
-/

namespace Chess.WonRegion
open Chess.Low

/-- `P` is closed under quiet moves in positions without castling rights. -/
def QC (P : Position → Prop) : Prop :=
  ∀ (B f : Board) (c : Color) (k : Kind) (x y : Sq) (pr : Option Kind),
    P ⟨B, c, noC, none⟩ → B x = some ⟨c, k⟩ → B y = none → (∀ s, f s = none → B s = none) →
    geo f c k x y pr = true →
    kingSafe (setSq (setSq B x none) y (some ⟨c, pr.getD k⟩)) c = true →
    P ⟨setSq (setSq B x none) y (some ⟨c, pr.getD k⟩), c.opp, noC, none⟩

theorem QC.reachable : QC Reachable := fun _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 =>
  quiet1 h1 h2 h3 h4 h5 h6

theorem QC.rch : QC Rch := fun _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 => quiet h1 h2 h3 h4 h5 h6

/-! ## Tempo men -/

def full : Board := fun _ => some ⟨.white, .pawn⟩

/-- The squares and the kinds of the white and of the black tempo man. -/
structure Tm where
  a : Sq
  a' : Sq
  ka : Kind
  c : Sq
  c' : Sq
  kc : Kind

def Tm.sq (T : Tm) (s : Sq) : Bool := s == T.a || s == T.a' || s == T.c || s == T.c'

def Tm.ok (T : Tm) : Bool :=
  T.a != T.a' && T.c != T.c' && T.a != T.c && T.a != T.c' && T.a' != T.c && T.a' != T.c' &&
  geo full .white T.ka T.a T.a' none && geo full .white T.ka T.a' T.a none &&
  geo full .black T.kc T.c T.c' none && geo full .black T.kc T.c' T.c none

def Tm.w (T : Tm) (u : Bool) : Sq := if u then T.a' else T.a
def Tm.b (T : Tm) (v : Bool) : Sq := if v then T.c' else T.c

def put (T : Tm) (b : Board) (u v : Bool) : Board :=
  setSq (setSq b (T.w u) (some ⟨.white, T.ka⟩)) (T.b v) (some ⟨.black, T.kc⟩)

/-- `b` has the property `P` with all places of the tempo men and either side to move. -/
def R (P : Position → Prop) (T : Tm) (b : Board) : Prop :=
  ∀ u v t, P ⟨put T b u v, t, noC, none⟩

/-- The tempo squares are empty in `b`. -/
def Free (T : Tm) (b : Board) : Prop := ∀ s, T.sq s = true → b s = none

/-- No king is attacked, wherever the tempo men stand. -/
def KS (T : Tm) (b : Board) : Prop := ∀ u v c, kingSafe (put T b u v) c = true

theorem Tm.facts {T : Tm} (h : T.ok = true) :
    (T.a ≠ T.a' ∧ T.c ≠ T.c' ∧ T.a ≠ T.c ∧ T.a ≠ T.c' ∧ T.a' ≠ T.c ∧ T.a' ≠ T.c') ∧
    geo full .white T.ka T.a T.a' none = true ∧ geo full .white T.ka T.a' T.a none = true ∧
    geo full .black T.kc T.c T.c' none = true ∧ geo full .black T.kc T.c' T.c none = true := by
  simpa [Tm.ok, and_assoc] using h

theorem Tm.w_sq (T : Tm) (u : Bool) : T.sq (T.w u) = true := by cases u <;> simp [Tm.w, Tm.sq]
theorem Tm.b_sq (T : Tm) (v : Bool) : T.sq (T.b v) = true := by cases v <;> simp [Tm.b, Tm.sq]

theorem Tm.w_ne {T : Tm} (hT : T.ok = true) (u v : Bool) : T.w u ≠ T.b v := by
  obtain ⟨⟨n1, n2, n3, n4, n5, n6⟩, -⟩ := T.facts hT
  cases u <;> cases v <;> assumption

theorem flip_w {P : Position → Prop} (hP : QC P) {T : Tm} (hT : T.ok = true) {b : Board}
    (hb : KS T b) (hf : Free T b) {u v : Bool} (h : P ⟨put T b u v, .white, noC, none⟩) :
    P ⟨put T b (!u) v, .black, noC, none⟩ := by
  obtain ⟨⟨n1, -⟩, s1, s2, -⟩ := T.facts hT
  have hx := hf _ (T.w_sq u)
  have hx' := hf _ (T.w_sq (!u))
  have h2 := T.w_ne hT u v
  have h3 := T.w_ne hT (!u) v
  have h1 : T.w u ≠ T.w (!u) := by cases u; exact n1; exact n1.symm
  have hs : geo full .white T.ka (T.w u) (T.w (!u)) none = true := by cases u; exact s1; exact s2
  have e : setSq (setSq (put T b u v) (T.w u) none) (T.w (!u)) (some ⟨.white, T.ka⟩) =
      put T b (!u) v := by
    simp only [put]
    generalize T.w u = x at *
    generalize T.w (!u) = x' at *
    generalize T.b v = y at *
    funext s
    simp only [setSq]
    by_cases a1 : s = x' <;> by_cases a2 : s = x <;> by_cases a3 : s = y <;> simp_all
  have := hP (put T b u v) full .white T.ka (T.w u) (T.w (!u)) none h
    (by simp [put, setSq, h2]) (by simp [put, setSq, h3, h1.symm, hx'])
    (fun s hs => by simp [full] at hs) hs
    (by simp only [Option.getD]; rw [e]; exact hb _ _ _)
  simp only [Option.getD] at this
  rw [e] at this; exact this

theorem flip_b {P : Position → Prop} (hP : QC P) {T : Tm} (hT : T.ok = true) {b : Board}
    (hb : KS T b) (hf : Free T b) {u v : Bool} (h : P ⟨put T b u v, .black, noC, none⟩) :
    P ⟨put T b u (!v), .white, noC, none⟩ := by
  obtain ⟨⟨-, n1, -⟩, -, -, s1, s2⟩ := T.facts hT
  have hx := hf _ (T.b_sq v)
  have hx' := hf _ (T.b_sq (!v))
  have h2 := T.w_ne hT u v
  have h3 := T.w_ne hT u (!v)
  have h1 : T.b v ≠ T.b (!v) := by cases v; exact n1; exact n1.symm
  have hs : geo full .black T.kc (T.b v) (T.b (!v)) none = true := by cases v; exact s1; exact s2
  have e : setSq (setSq (put T b u v) (T.b v) none) (T.b (!v)) (some ⟨.black, T.kc⟩) =
      put T b u (!v) := by
    simp only [put]
    generalize T.b v = x at *
    generalize T.b (!v) = x' at *
    generalize T.w u = y at *
    funext s
    simp only [setSq]
    by_cases a1 : s = x' <;> by_cases a2 : s = x <;> by_cases a3 : s = y <;> simp_all
  have := hP (put T b u v) full .black T.kc (T.b v) (T.b (!v)) none h
    (by simp [put, setSq]) (by simp [put, setSq, h3.symm, h1.symm, hx'])
    (fun s hs => by simp [full] at hs) hs
    (by simp only [Option.getD]; rw [e]; exact hb _ _ _)
  simp only [Option.getD] at this
  rw [e] at this; exact this

/-- If all places of the tempo men occur with one side to move, they occur with both. -/
theorem R.of_side {P : Position → Prop} (hP : QC P) {T : Tm} (hT : T.ok = true) {b : Board}
    (hb : KS T b) (hf : Free T b)
    (c : Color) (h : ∀ u v, P ⟨put T b u v, c, noC, none⟩) : R P T b := by
  intro u v t
  cases c <;> cases t
  · exact h u v
  · simpa using flip_w hP hT hb hf (h (!u) v)
  · simpa using flip_b hP hT hb hf (h u (!v))
  · exact h u v

/-- Two positions of different parity give all eight. -/
theorem R.of_two {P : Position → Prop} (hP : QC P) {T : Tm} (hT : T.ok = true) {b : Board}
    (hb : KS T b) (hf : Free T b)
    (h1 : P ⟨put T b false false, .white, noC, none⟩)
    (h2 : P ⟨put T b true false, .white, noC, none⟩) : R P T b := by
  refine R.of_side hP hT hb hf .white fun u v => ?_
  have g1 := flip_b hP hT hb hf (flip_w hP hT hb hf h1)
  have g2 := flip_b hP hT hb hf (flip_w hP hT hb hf h2)
  cases u <;> cases v <;> assumption

theorem sq_ne {T : Tm} {x z : Sq} (hx : T.sq x = true) (hz : T.sq z = false) : z ≠ x := by
  rintro rfl; rw [hx] at hz; cases hz

/-- The man `p` goes from `x` to `y` and is a man `q` there. -/
def mv (b : Board) (x y : Sq) (q : Piece) : Board := setSq (setSq b x none) y (some q)

/-- One quiet move of a man other than the tempo men. -/
theorem R.move {P : Position → Prop} (hP : QC P) {T : Tm} (hT : T.ok = true) {b f : Board}
    (hf : Free T b) {c : Color} {k : Kind} {x y : Sq} {pr : Option Kind}
    (hb' : KS T (mv b x y ⟨c, pr.getD k⟩)) (hx : b x = some ⟨c, k⟩) (hy : b y = none)
    (ty : T.sq y = false) (he : ∀ s, f s = none → b s = none ∧ T.sq s = false)
    (hg : geo f c k x y pr = true) (h : R P T b) : R P T (mv b x y ⟨c, pr.getD k⟩) := by
  have tx : T.sq x = false := by
    cases e : T.sq x with
    | false => rfl
    | true => rw [hf x e] at hx; cases hx
  have hxy : x ≠ y := by rintro rfl; rw [hx] at hy; cases hy
  have hf' : Free T (mv b x y ⟨c, pr.getD k⟩) := by
    intro s hs
    have : s ≠ y := by rintro rfl; rw [ty] at hs; cases hs
    simp [mv, setSq, this, hf s hs]
  refine R.of_side hP hT hb' hf' c.opp fun u v => ?_
  have hr := h u v c
  have hk := hb' u v c
  have hu := T.w_sq u
  have hv := T.b_sq v
  have xu := sq_ne hu tx
  have xv := sq_ne hv tx
  have yu := sq_ne hu ty
  have yv := sq_ne hv ty
  have e : setSq (setSq (put T b u v) x none) y (some ⟨c, pr.getD k⟩) =
      put T (mv b x y ⟨c, pr.getD k⟩) u v := by
    funext s
    simp only [put, setSq, mv]
    by_cases a1 : s = y
    · subst a1; simp [yu, yv]
    · by_cases a2 : s = x
      · subst a2; simp [hxy, xu, xv]
      · simp [a1, a2]
  have := hP (put T b u v) f c k x y pr hr
    (by simp [put, setSq, xu, xv, hx]) (by simp [put, setSq, yu, yv, hy])
    (fun s hs => by
      obtain ⟨g1, g3⟩ := he s hs
      simp [put, setSq, sq_ne hu g3, sq_ne hv g3, g1]) hg
    (by rw [e]; exact hk)
  rw [e] at this
  exact this

/-! ## Boards known in part -/

/-- The number of a content of a square: 0 empty, 1 to 6 the white pawn, knight, bishop, rook,
queen, king, and 7 to 12 the black ones. -/
def cod : Option Piece → Nat
  | none => 0
  | some ⟨.white, .pawn⟩ => 1
  | some ⟨.white, .knight⟩ => 2
  | some ⟨.white, .bishop⟩ => 3
  | some ⟨.white, .rook⟩ => 4
  | some ⟨.white, .queen⟩ => 5
  | some ⟨.white, .king⟩ => 6
  | some ⟨.black, .pawn⟩ => 7
  | some ⟨.black, .knight⟩ => 8
  | some ⟨.black, .bishop⟩ => 9
  | some ⟨.black, .rook⟩ => 10
  | some ⟨.black, .queen⟩ => 11
  | some ⟨.black, .king⟩ => 12

theorem cod_inj {a b : Option Piece} (h : cod a = cod b) : a = b := by
  rcases a with _ | ⟨c, k⟩ <;> rcases b with _ | ⟨c', k'⟩
  · rfl
  · cases c' <;> cases k' <;> cases h
  · cases c <;> cases k <;> cases h
  · cases c <;> cases k <;> cases c' <;> cases k' <;> first | rfl | cases h

/-- A board known in part: for each square the set of possible contents, one bit for each. -/
abbrev Abs := Sq → Nat

def Mem (A : Abs) (b : Board) : Prop := ∀ s, (A s).testBit (cod (b s)) = true

def aset (A : Abs) (s : Sq) (m : Nat) : Abs := fun t => if t = s then m else A t

theorem Mem.set {A : Abs} {b : Board} (h : Mem A b) {s : Sq} {m : Nat} {v : Option Piece}
    (hv : m.testBit (cod v) = true) : Mem (aset A s m) (setSq b s v) := by
  intro t
  simp only [aset, setSq]
  split
  · exact hv
  · exact h t

theorem Mem.none {A : Abs} {b : Board} (h : Mem A b) {s : Sq} (hs : A s = 1) : b s = none := by
  have := h s
  rw [hs] at this
  have h0 : cod (b s) = 0 := by
    cases h : cod (b s) with
    | zero => rfl
    | succ n => rw [h, Nat.testBit_succ] at this; simp at this
  exact cod_inj (h0.trans rfl)

/-- No man of the set `bad` can be the first one on the line. -/
def lineOK (A : Abs) (bad : Nat) : List Sq → Bool
  | [] => true
  | s :: l => (A s &&& bad) == 0 && (A s % 2 == 0 || lineOK A bad l)

theorem and_zero_bit {a m i : Nat} (h : (a &&& m) = 0) (ha : a.testBit i = true) :
    m.testBit i = false := by
  have := congrArg (fun n => n.testBit i) h
  simpa [Nat.testBit_and, ha] using this

theorem lineOK_sound {A : Abs} {b : Board} (hA : Mem A b) {bad : Nat} :
    ∀ {l : List Sq}, lineOK A bad l = true → ∀ p, firstMan b l = some p →
      bad.testBit (cod (some p)) = false
  | [], _, p, h => by cases h
  | s :: l, h, p, hp => by
    simp only [lineOK, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at h
    simp only [firstMan, List.findSome?_cons] at hp
    have hs := hA s
    cases hb : b s with
    | none =>
      rw [hb] at hp hs
      have h0 : A s % 2 = 1 := by
        simpa [cod, Nat.testBit_zero] using hs
      rcases h.2 with h2 | h2
      · omega
      · exact lineOK_sound hA h2 p hp
    | some q =>
      rw [hb] at hp hs
      simp only [Option.some.injEq] at hp
      subst hp
      exact and_zero_bit h.1 hs

def pc (c : Color) (k : Kind) : Nat := cod (some ⟨c, k⟩)

/-- No man of colour `c` attacks `t`. -/
def calmA (A : Abs) (c : Color) (t : Sq) : Bool :=
  (knightDirs.all fun d => (shift t d).all fun s => !(A s).testBit (pc c .knight)) &&
  (kingDirs.all fun d => (shift t d).all fun s => !(A s).testBit (pc c .king)) &&
  ([((1 : Int), -fwd c), (-1, -fwd c)].all fun d =>
    (shift t d).all fun s => !(A s).testBit (pc c .pawn)) &&
  (rookDirs.all fun d => lineOK A (2 ^ pc c .rook + 2 ^ pc c .queen) (ray t d)) &&
  (bishopDirs.all fun d => lineOK A (2 ^ pc c .bishop + 2 ^ pc c .queen) (ray t d))

/-- No king is attacked. -/
def safeA (A : Abs) : Bool :=
  [Color.white, Color.black].all fun c => allSq.all fun s =>
    !(A s).testBit (pc c .king) || calmA A c.opp s

theorem calmA_sound {A : Abs} {b : Board} (hA : Mem A b) {c : Color} {t : Sq}
    (h : calmA A c t = true) : attacked b c t = false := by
  simp only [calmA, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have st : ∀ (ds : List (Int × Int)) (k : Kind),
      (ds.all fun d => (shift t d).all fun s => !(A s).testBit (pc c k)) = true →
      (ds.any fun d => (shift t d).any fun s => b s == some ⟨c, k⟩) = false := by
    intro ds k h
    rw [List.any_eq_false]
    intro d hd
    have := List.all_eq_true.mp h d hd
    cases hs : shift t d with
    | none => simp
    | some s =>
      rw [hs] at this
      simp only [Option.all_some, Bool.not_eq_true'] at this
      simp only [Option.any_some, beq_iff_eq]
      intro e
      have h' := hA s
      rw [e] at h'
      rw [pc, h'] at this; cases this
  have sl : ∀ (ds : List (Int × Int)) (k : Kind),
      (ds.all fun d => lineOK A (2 ^ pc c k + 2 ^ pc c .queen) (ray t d)) = true →
      (2 ^ pc c k + 2 ^ pc c .queen).testBit (pc c k) = true →
      (2 ^ pc c k + 2 ^ pc c .queen).testBit (pc c .queen) = true →
      (ds.any fun d => firstMan b (ray t d) == some ⟨c, k⟩ ||
        firstMan b (ray t d) == some ⟨c, .queen⟩) = false := by
    intro ds k h e1 e2
    rw [List.any_eq_false]
    intro d hd
    have := lineOK_sound hA (List.all_eq_true.mp h d hd)
    simp only [Bool.or_eq_true, beq_iff_eq]
    rintro (e | e)
    · exact absurd ((this _ e).symm.trans e1) (by simp)
    · exact absurd ((this _ e).symm.trans e2) (by simp)
  simp only [attacked, Bool.or_eq_false_iff]
  refine ⟨⟨⟨⟨st _ _ h1, st _ _ h2⟩, st _ _ h3⟩, sl _ _ h4 ?_ ?_⟩, sl _ _ h5 ?_ ?_⟩ <;>
    cases c <;> decide

theorem safeA_sound {A : Abs} {b : Board} (hA : Mem A b) (h : safeA A = true) (c : Color) :
    kingSafe b c = true := by
  simp only [safeA, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  simp only [kingSafe, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, Bool.not_eq_true']
  intro s hs
  by_cases e : b s = some ⟨c, .king⟩
  · right
    refine calmA_sound hA ((h c (by cases c <;> simp) s hs).resolve_left ?_)
    have := hA s
    rw [e] at this
    rw [pc, this]; simp
  · exact .inl e

/-- The board `A` with the tempo men. -/
def putA (T : Tm) (A : Abs) (u v : Bool) : Abs :=
  aset (aset A (T.w u) (2 ^ pc .white T.ka)) (T.b v) (2 ^ pc .black T.kc)

/-- No king is attacked, and the tempo squares are empty. -/
def safeT (T : Tm) (A : Abs) : Bool :=
  A T.a == 1 && A T.a' == 1 && A T.c == 1 && A T.c' == 1 &&
  [false, true].all fun u => [false, true].all fun v => safeA (putA T A u v)

theorem safeT_free {T : Tm} {A : Abs} (h : safeT T A = true) {b : Board} (hb : Mem A b) :
    Free T b := by
  simp only [safeT, Bool.and_eq_true, beq_iff_eq] at h
  intro s hs
  simp only [Tm.sq, Bool.or_eq_true, beq_iff_eq] at hs
  rcases hs with ((rfl | rfl) | rfl) | rfl
  · exact hb.none h.1.1.1.1
  · exact hb.none h.1.1.1.2
  · exact hb.none h.1.1.2
  · exact hb.none h.1.2

theorem safeT_ks {T : Tm} {A : Abs} (h : safeT T A = true) {b : Board} (hb : Mem A b) :
    KS T b := by
  simp only [safeT, Bool.and_eq_true, List.all_eq_true] at h
  intro u v c
  refine safeA_sound (A := putA T A u v) ?_ (h.2 u (by cases u <;> simp) v (by cases v <;> simp)) c
  exact (hb.set (by simp [pc, Nat.testBit_two_pow_self])).set (by simp [pc, Nat.testBit_two_pow_self])

/-! ## Connected boards -/

/-- `b` and `b'` are reached from each other. -/
def Cn (P : Position → Prop) (T : Tm) (b b' : Board) : Prop := R P T b ↔ R P T b'

theorem Cn.rfl {P T b} : Cn P T b b := Iff.rfl
theorem Cn.symm {P T b b'} (h : Cn P T b b') : Cn P T b' b := Iff.symm h
theorem Cn.trans {P T b b' b''} (h : Cn P T b b') (h' : Cn P T b' b'') : Cn P T b b'' :=
  Iff.trans h h'

theorem mv_back {b : Board} {x y : Sq} {p : Piece} (hx : b x = some p) (hy : b y = none) :
    mv (mv b x y p) y x p = b := by
  funext s
  simp only [mv, setSq]
  by_cases h1 : s = x
  · subst h1; simp [hx]
  · by_cases h2 : s = y
    · subst h2; simp [h1, hy]
    · simp [h1, h2]

/-- A quiet move of a man that is no pawn, and back. -/
theorem Cn.move {P : Position → Prop} (hP : QC P) {T : Tm} (hT : T.ok = true) {b f : Board}
    (hf : Free T b) {p : Piece} {x y : Sq} (hb : KS T b) (hb' : KS T (mv b x y p))
    (hx : b x = some p) (hy : b y = none) (ty : T.sq y = false)
    (he : ∀ s, f s = none → b s = none ∧ T.sq s = false ∧ s ≠ y)
    (hg : geo f p.color p.kind x y none = true) (hg' : geo f p.color p.kind y x none = true) :
    Cn P T b (mv b x y p) := by
  have hxy : x ≠ y := by rintro rfl; rw [hx] at hy; cases hy
  have tx : T.sq x = false := by
    cases e : T.sq x with
    | false => rfl
    | true => rw [hf x e] at hx; cases hx
  constructor
  · intro h
    exact R.move (pr := none) hP hT hf hb' hx hy ty (fun s hs => ⟨(he s hs).1, (he s hs).2.1⟩) hg h
  · intro h
    have hf' : Free T (mv b x y p) := by
      intro s hs
      have : s ≠ y := by rintro rfl; rw [ty] at hs; cases hs
      simp [mv, setSq, this, hf s hs]
    have := R.move (pr := none) (b := mv b x y p) (f := f) (x := y) (y := x) (c := p.color)
      (k := p.kind) hP hT hf'
      (by simp only [Option.getD]; rw [mv_back hx hy]; exact hb)
      (by simp [mv, setSq]) (by simp [mv, setSq, hxy]) tx
      (fun s hs => by
        obtain ⟨g1, g2, g3⟩ := he s hs
        exact ⟨by simp [mv, setSq, g3, g1], g2⟩) hg' h
    simp only [Option.getD] at this
    rwa [mv_back hx hy] at this

end Chess.WonRegion
