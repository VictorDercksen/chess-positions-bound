import ChessBound.LowSym

/-!
# The tempo rooks

Each side has a rook that goes back and forth between two neighbouring squares, so that any
other man can make several moves in a row.
-/

namespace Chess.Low

/-! ## The tempo rooks -/

/-- The two squares of the white and of the black tempo rook. -/
structure Tmp where
  a : Sq
  a' : Sq
  c : Sq
  c' : Sq

def full : Board := fun _ => some ⟨.white, .pawn⟩

def Tmp.sq (T : Tmp) (s : Sq) : Bool := s == T.a || s == T.a' || s == T.c || s == T.c'

/-- The four squares are different and the squares of each pair are neighbours. -/
def Tmp.ok (T : Tmp) : Bool :=
  T.a != T.a' && T.c != T.c' && T.a != T.c && T.a != T.c' && T.a' != T.c && T.a' != T.c' &&
  slideOk full rookDirs T.a T.a' && slideOk full rookDirs T.a' T.a &&
  slideOk full rookDirs T.c T.c' && slideOk full rookDirs T.c' T.c

def put (b : Board) (x y : Sq) : Board :=
  setSq (setSq b x (some ⟨.white, .rook⟩)) y (some ⟨.black, .rook⟩)

/-- The squares of the black rook in the image that turns the board and exchanges the colours.
No white rook may be left there; so the images are different families. -/
def Tmp.av (T : Tmp) (z : Sq) : Bool := z.val + T.c.val == 63 || z.val + T.c'.val == 63

/-- The first or the second square of the white rook. -/
def Tmp.w (T : Tmp) (u : Bool) : Sq := if u then T.a' else T.a

/-- The first or the second square of the black rook. -/
def Tmp.b (T : Tmp) (v : Bool) : Sq := if v then T.c' else T.c

/-- `b` without tempo rooks is reachable with all places of the rooks and either side to move. -/
def R (T : Tmp) (b : Board) : Prop :=
  ∀ u v t, Rch ⟨put b (T.w u) (T.b v), t, noC, none⟩

theorem safe_put {b : Board} (h : Safe b) {x y : Sq} (hx : b x = none) (hy : b y = none)
    (hxy : x ≠ y) : Safe (put b x y) :=
  (h.set hx rfl).set (by simp [setSq, hxy.symm, hy]) rfl

theorem toggle_w {b : Board} {x x' y : Sq} (h : kingSafe (put b x' y) .white = true) (hx : b x = none) (hx' : b x' = none)
    (hy : b y = none) (h1 : x ≠ x') (h2 : x ≠ y) (h3 : x' ≠ y)
    (hs : slideOk full rookDirs x x' = true)
    (hr : Rch ⟨put b x y, .white, noC, none⟩) :
    Rch ⟨put b x' y, .black, noC, none⟩ := by
  have e : setSq (setSq (put b x y) x none) x' (some ⟨.white, .rook⟩) = put b x' y := by
    funext s
    simp only [put, setSq]
    by_cases a1 : s = x' <;> by_cases a2 : s = x <;> by_cases a3 : s = y <;> simp_all
  have := quiet (f := full) (x := x) (y := x') (k := .rook) (pr := none) hr
    (by simp [put, setSq, h2]) (by simp [put, setSq, h3, h1.symm, hx'])
    (fun s hs => by simp [full] at hs) (by simpa [geo] using hs)
    (by simp only [Option.getD]; rw [e]; exact h)
  simp only [Option.getD] at this
  rw [e] at this; exact this

theorem toggle_b {b : Board} {x y y' : Sq} (h : kingSafe (put b x y') .black = true) (hx : b x = none) (hy : b y = none)
    (hy' : b y' = none) (h1 : y ≠ y') (h2 : x ≠ y) (h3 : x ≠ y')
    (hs : slideOk full rookDirs y y' = true)
    (hr : Rch ⟨put b x y, .black, noC, none⟩) :
    Rch ⟨put b x y', .white, noC, none⟩ := by
  have e : setSq (setSq (put b x y) y none) y' (some ⟨.black, .rook⟩) = put b x y' := by
    funext s
    simp only [put, setSq]
    by_cases a1 : s = y' <;> by_cases a2 : s = y <;> by_cases a3 : s = x <;> simp_all
  have := quiet (f := full) (x := y) (y := y') (k := .rook) (pr := none) hr
    (by simp [put, setSq]) (by simp [put, setSq, h3.symm, h1.symm, hy'])
    (fun s hs => by simp [full] at hs) (by simpa [geo] using hs)
    (by simp only [Option.getD]; rw [e]; exact h)
  simp only [Option.getD] at this
  rw [e] at this; exact this

/-- The tempo squares are empty in `b`. -/
def Free (T : Tmp) (b : Board) : Prop := ∀ s, T.sq s = true → b s = none

theorem Tmp.facts {T : Tmp} (h : T.ok = true) :
    (T.a ≠ T.a' ∧ T.c ≠ T.c' ∧ T.a ≠ T.c ∧ T.a ≠ T.c' ∧ T.a' ≠ T.c ∧ T.a' ≠ T.c') ∧
    slideOk full rookDirs T.a T.a' = true ∧ slideOk full rookDirs T.a' T.a = true ∧
    slideOk full rookDirs T.c T.c' = true ∧ slideOk full rookDirs T.c' T.c = true := by
  simpa [Tmp.ok, and_assoc] using h

theorem Free.all {T : Tmp} {b : Board} (h : Free T b) :
    b T.a = none ∧ b T.a' = none ∧ b T.c = none ∧ b T.c' = none :=
  ⟨h _ (by simp [Tmp.sq]), h _ (by simp [Tmp.sq]), h _ (by simp [Tmp.sq]), h _ (by simp [Tmp.sq])⟩

theorem Tmp.w_sq (T : Tmp) (u : Bool) : T.sq (T.w u) = true := by cases u <;> simp [Tmp.w, Tmp.sq]

theorem Tmp.b_sq (T : Tmp) (v : Bool) : T.sq (T.b v) = true := by cases v <;> simp [Tmp.b, Tmp.sq]

theorem Tmp.w_ne {T : Tmp} (hT : T.ok = true) (u v : Bool) : T.w u ≠ T.b v := by
  obtain ⟨⟨n1, n2, n3, n4, n5, n6⟩, -⟩ := T.facts hT
  cases u <;> cases v <;> assumption

/-- No king is attacked, wherever the tempo rooks stand. -/
def KS (T : Tmp) (b : Board) : Prop :=
  ∀ u v c, kingSafe (put b (T.w u) (T.b v)) c = true

theorem Safe.ks {T : Tmp} (hT : T.ok = true) {b : Board} (h : Safe b) (hf : Free T b) : KS T b :=
  fun u v c => (safe_put h (hf _ (T.w_sq u)) (hf _ (T.b_sq v)) (T.w_ne hT u v)).both c

/-- The white rook goes to its other square. -/
theorem flip_w {T : Tmp} (hT : T.ok = true) {b : Board} (hb : KS T b) (hf : Free T b) {u v : Bool}
    (h : Rch ⟨put b (T.w u) (T.b v), .white, noC, none⟩) :
    Rch ⟨put b (T.w (!u)) (T.b v), .black, noC, none⟩ := by
  obtain ⟨⟨n1, -⟩, s1, s2, -⟩ := T.facts hT
  refine toggle_w (hb _ _ _) (hf _ (T.w_sq u)) (hf _ (T.w_sq _)) (hf _ (T.b_sq v)) ?_ (T.w_ne hT _ _)
    (T.w_ne hT _ _) ?_ h
  · cases u
    · exact n1
    · exact n1.symm
  · cases u <;> assumption

/-- The black rook goes to its other square. -/
theorem flip_b {T : Tmp} (hT : T.ok = true) {b : Board} (hb : KS T b) (hf : Free T b) {u v : Bool}
    (h : Rch ⟨put b (T.w u) (T.b v), .black, noC, none⟩) :
    Rch ⟨put b (T.w u) (T.b (!v)), .white, noC, none⟩ := by
  obtain ⟨⟨-, n2, -⟩, -, -, s3, s4⟩ := T.facts hT
  refine toggle_b (hb _ _ _) (hf _ (T.w_sq u)) (hf _ (T.b_sq v)) (hf _ (T.b_sq _)) ?_ (T.w_ne hT _ _)
    (T.w_ne hT _ _) ?_ h
  · cases v
    · exact n2
    · exact n2.symm
  · cases v <;> assumption

/-- If all places of the rooks occur with one side to move, they occur with both. -/
theorem R.of_side {T : Tmp} (hT : T.ok = true) {b : Board} (hb : KS T b) (hf : Free T b)
    (c : Color) (h : ∀ u v, Rch ⟨put b (T.w u) (T.b v), c, noC, none⟩) : R T b := by
  intro u v t
  cases c <;> cases t
  · exact h u v
  · simpa using flip_w hT hb hf (h (!u) v)
  · simpa using flip_b hT hb hf (h u (!v))
  · exact h u v

/-- Two positions of different parity give all eight. -/
theorem R.of_two {T : Tmp} (hT : T.ok = true) {b : Board} (hb : KS T b) (hf : Free T b)
    (h1 : Rch ⟨put b (T.w false) (T.b false), .white, noC, none⟩)
    (h2 : Rch ⟨put b (T.w true) (T.b false), .white, noC, none⟩) : R T b := by
  refine R.of_side hT hb hf .white fun u v => ?_
  have g1 := flip_b hT hb hf (flip_w hT hb hf h1)
  have g2 := flip_b hT hb hf (flip_w hT hb hf h2)
  cases u <;> cases v <;> assumption

theorem sq_ne {T : Tmp} {x z : Sq} (hx : T.sq x = true) (hz : T.sq z = false) : z ≠ x := by
  rintro rfl; rw [hx] at hz; cases hz

/-- One quiet move of a man other than the tempo rooks. -/
theorem R.move {T : Tmp} (hT : T.ok = true) {b f : Board} (hf : Free T b)
    {c : Color} {k : Kind} {x y : Sq} {pr : Option Kind}
    (hb' : KS T (setSq b y (some ⟨c, pr.getD k⟩))) (hx : b x = none) (hy : b y = none)
    (tx : T.sq x = false) (ty : T.sq y = false) (hxy : x ≠ y)
    (he : ∀ s, f s = none → b s = none ∧ s ≠ x ∧ T.sq s = false)
    (hg : geo f c k x y pr = true) (h : R T (setSq b x (some ⟨c, k⟩))) :
    R T (setSq b y (some ⟨c, pr.getD k⟩)) := by
  have hf' : Free T (setSq b y (some ⟨c, pr.getD k⟩)) := by
    intro s hs
    have : s ≠ y := by rintro rfl; rw [ty] at hs; cases hs
    simp [setSq, this, hf s hs]
  refine R.of_side hT hb' hf' c.opp fun u v => ?_
  have hr := h u v c
  have hk := hb' u v c
  have hu := T.w_sq u
  have hv := T.b_sq v
  generalize T.w u = u at *
  generalize T.b v = v at *
  have xu := sq_ne hu tx
  have xv := sq_ne hv tx
  have yu := sq_ne hu ty
  have yv := sq_ne hv ty
  have e : setSq (setSq (put (setSq b x (some ⟨c, k⟩)) u v) x none) y (some ⟨c, pr.getD k⟩) =
      put (setSq b y (some ⟨c, pr.getD k⟩)) u v := by
    funext s
    simp only [put, setSq]
    by_cases a1 : s = y
    · subst a1; simp [yu, yv]
    · by_cases a2 : s = x
      · subst a2; simp [hxy, xu, xv, hx]
      · simp [a1, a2]
  have := quiet (f := f) (x := x) (y := y) (k := k) (pr := pr) hr
    (by simp [put, setSq, xu, xv]) (by simp [put, setSq, yu, yv, hxy.symm, hy])
    (fun s hs => by
      obtain ⟨g1, g2, g3⟩ := he s hs
      simp [put, setSq, sq_ne hu g3, sq_ne hv g3, g2, g1]) hg
    (by rw [e]; exact hk)
  rw [e] at this
  exact this

end Chess.Low
