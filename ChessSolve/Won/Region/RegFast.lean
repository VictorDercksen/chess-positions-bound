import ChessSolve.Won.Region.RegCanon

/-!
# Fast checks

A board known in part is packed into one number with 16 bits for each square, and the kings
are looked for with masks. The fast checks imply the checks of the theorems.
-/

namespace Chess.WonRegion
open Chess.Low

noncomputable def fldN (N s : Nat) : Nat := Nat.land (Nat.shiftRight N (Nat.mul 16 s)) 65535

theorem fldN_bit (N s j : Nat) : (fldN N s).testBit j = (decide (j < 16) && N.testBit (16 * s + j)) := by
  show ((N >>> (16 * s)) &&& 65535).testBit j = _
  rw [Nat.testBit_and, Nat.testBit_shiftRight, show 65535 = 2 ^ 16 - 1 from rfl,
    Nat.testBit_two_pow_sub_one, Bool.and_comm]

noncomputable def ofN (N : Nat) : Abs := fun s => fldN N s.val

noncomputable def asetN (N s m : Nat) : Nat :=
  Nat.lor (Nat.xor N (Nat.shiftLeft (fldN N s) (Nat.mul 16 s))) (Nat.shiftLeft m (Nat.mul 16 s))

theorem ofN_aset (N : Nat) (s : Sq) {m : Nat} (hm : m < 2 ^ 16) :
    ofN (asetN N s.val m) = aset (ofN N) s m := by
  funext t
  apply Nat.eq_of_testBit_eq
  intro j
  have e : asetN N s.val m = (N ^^^ (fldN N s.val) <<< (16 * s.val)) ||| m <<< (16 * s.val) := rfl
  simp only [ofN, aset, fldN_bit, e, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_shiftLeft]
  by_cases hj : j < 16
  · by_cases hts : t = s
    · subst hts
      have h1 : 16 * t.val + j ≥ 16 * t.val := by omega
      have h2 : 16 * t.val + j - 16 * t.val = j := by omega
      simp [h1, h2, hj]
    · have hne : t.val ≠ s.val := fun h => hts (Fin.ext h)
      simp only [hts, ite_false, hj, decide_true, Bool.true_and, fldN_bit]
      by_cases h1 : 16 * t.val + j ≥ 16 * s.val
      · have h2 : ¬ 16 * t.val + j - 16 * s.val < 16 := by omega
        rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide)
          (by omega : 16 ≤ 16 * t.val + j - 16 * s.val)))]
        simp [h2]
      · simp [h1]
  · by_cases hts : t = s
    · subst hts
      have h3 : m.testBit j = false := Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [hj, h3]
    · simp [hj, hts, fldN_bit]

/-- Squares are made empty. -/
noncomputable def azN (N : Nat) (Z : List Sq) : Nat :=
  List.rec (motive := fun _ => Nat) N (fun s _ ih => asetN ih s.val 1) Z

theorem ofN_az (N : Nat) : ∀ Z : List Sq, ofN (azN N Z) = Az (ofN N) Z
  | [] => by funext s; simp [azN, Az]
  | z :: Z => by
    have e : azN N (z :: Z) = asetN (azN N Z) z.val 1 := rfl
    rw [e, ofN_aset _ _ (by decide), ofN_az N Z]
    funext s
    simp only [aset, Az, List.contains_cons]
    by_cases h : s = z
    · subst h; simp
    · simp [h]

/-! ## Safety of the kings -/

/-- The number with the given bits. -/
def bitsL (l : List Nat) : Nat := l.foldr (fun i a => 2 ^ i ||| a) 0

theorem bitsL_bit {l : List Nat} {i : Nat} (h : i ∈ l) : (bitsL l).testBit i = true := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    simp only [bitsL, List.foldr_cons, Nat.testBit_or, Bool.or_eq_true]
    rcases List.mem_cons.mp h with rfl | h
    · left; simp [Nat.testBit_two_pow_self]
    · exact .inr (ih h)

/-- The bits of the men of colour `c` that attack `t` from a fixed distance. -/
def leap (c : Color) (t : Sq) : List Nat :=
  (knightDirs.filterMap fun d => (shift t d).map fun s => 16 * s.val + pc c .knight) ++
  ((kingDirs.filterMap fun d => (shift t d).map fun s => 16 * s.val + pc c .king) ++
  ([((1 : Int), -fwd c), (-1, -fwd c)].filterMap fun d =>
    (shift t d).map fun s => 16 * s.val + pc c .pawn))

noncomputable def lineN (N bad : Nat) (l : List Sq) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun s _ ih =>
    force (fldN N s.val) fun x => Nat.beq (Nat.land x bad) 0 && (Nat.beq (Nat.land x 1) 0 || ih)) l

theorem lineN_eq (N bad : Nat) : ∀ l, lineN N bad l = lineOK (ofN N) bad l
  | [] => rfl
  | s :: l => by
    have e : lineN N bad (s :: l) = force (fldN N s.val) fun x =>
      Nat.beq (Nat.land x bad) 0 && (Nat.beq (Nat.land x 1) 0 || lineN N bad l) := rfl
    rw [e, force_eq, lineN_eq N bad l, lineOK]
    have h1 : Nat.land (fldN N s.val) 1 = fldN N s.val % 2 := Nat.and_one_is_mod _
    rw [h1]; rfl

/-- The only king of the colour stands on `k` and is not attacked. -/
noncomputable def calmN (N : Nat) (c : Color) (k : Sq) : Bool :=
  Nat.beq (Nat.land N (bitsL (allSq.map fun s => 16 * s.val + pc c .king)))
    (Nat.pow 2 (16 * k.val + pc c .king)) &&
  Nat.beq (Nat.land N (bitsL (leap c.opp k))) 0 &&
  (rookDirs.all fun d => lineN N (2 ^ pc c.opp .rook + 2 ^ pc c.opp .queen) (ray k d)) &&
  (bishopDirs.all fun d => lineN N (2 ^ pc c.opp .bishop + 2 ^ pc c.opp .queen) (ray k d))

theorem pc_lt (c : Color) (k : Kind) : pc c k < 16 := by cases c <;> cases k <;> decide

theorem ofN_bit (N : Nat) (s : Sq) {j : Nat} (hj : j < 16) :
    (ofN N s).testBit j = N.testBit (16 * s.val + j) := by simp [ofN, fldN_bit, hj]

theorem calmN_sound {N : Nat} {c : Color} {k : Sq} (h : calmN N c k = true) :
    ∀ s : Sq, (!(ofN N s).testBit (pc c .king) || calmA (ofN N) c.opp s) = true := by
  simp only [calmN, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have h1 : N &&& bitsL (allSq.map fun s => 16 * s.val + pc c .king) =
      2 ^ (16 * k.val + pc c .king) := Nat.eq_of_beq_eq_true h1
  have h2 : N &&& bitsL (leap c.opp k) = 0 := Nat.eq_of_beq_eq_true h2
  intro s
  by_cases hs : s = k
  · subst hs
    have hl : ∀ i, i ∈ leap c.opp s → N.testBit i = false := by
      intro i hi
      have := congrArg (fun n => n.testBit i) h2
      simpa [Nat.testBit_and, bitsL_bit hi] using this
    simp only [leap, List.mem_append, List.mem_filterMap, Option.map_eq_some_iff] at hl
    have key : ∀ (ds : List (Int × Int)) (kk : Kind),
        (∀ d ∈ ds, ∀ t, shift s d = some t → N.testBit (16 * t.val + pc c.opp kk) = false) →
        (ds.all fun d => (shift s d).all fun t => !(ofN N t).testBit (pc c.opp kk)) = true := by
      intro ds kk h
      rw [List.all_eq_true]
      intro d hd
      cases ht : shift s d with
      | none => rfl
      | some t => simp only [Option.all_some]; rw [ofN_bit _ _ (pc_lt _ _), h d hd t ht]; rfl
    have : calmA (ofN N) c.opp s = true := by
      simp only [calmA, Bool.and_eq_true]
      refine ⟨⟨⟨⟨key _ _ ?_, key _ _ ?_⟩, key _ _ ?_⟩, ?_⟩, ?_⟩
      · exact fun d hd t ht => hl _ (.inl ⟨d, hd, t, ht, rfl⟩)
      · exact fun d hd t ht => hl _ (.inr (.inl ⟨d, hd, t, ht, rfl⟩))
      · exact fun d hd t ht => hl _ (.inr (.inr ⟨d, hd, t, ht, rfl⟩))
      · simpa only [lineN_eq] using h3
      · simpa only [lineN_eq] using h4
    rw [this]; simp
  · have h5 := congrArg (fun n => n.testBit (16 * s.val + pc c .king)) h1
    have h6 : (bitsL (allSq.map fun s => 16 * s.val + pc c .king)).testBit
        (16 * s.val + pc c .king) = true := bitsL_bit (List.mem_map.mpr ⟨s, mem_all s, rfl⟩)
    have hne : k.val ≠ s.val := fun h => hs (Fin.ext h.symm)
    have h7 : ¬ 16 * k.val + pc c .king = 16 * s.val + pc c .king := by omega
    simp only [Nat.testBit_and, h6, Bool.and_true, Nat.testBit_two_pow, h7, decide_false] at h5
    rw [ofN_bit _ _ (pc_lt _ _), h5]; rfl

/-- The squares of the kings. -/
abbrev Ks := Sq × Sq

noncomputable def safeN (K : Ks) (N : Nat) : Bool := calmN N .white K.1 && calmN N .black K.2

theorem safeN_sound {K : Ks} {N : Nat} (h : safeN K N = true) : safeA (ofN N) = true := by
  simp only [safeN, Bool.and_eq_true] at h
  simp only [safeA, List.all_eq_true]
  intro c hc s _
  cases c
  · exact calmN_sound h.1 s
  · exact calmN_sound h.2 s

noncomputable def safeTN (K : Ks) (T : Tm) (N : Nat) : Bool :=
  Nat.beq (fldN N T.a.val) 1 && Nat.beq (fldN N T.a'.val) 1 && Nat.beq (fldN N T.c.val) 1 &&
  Nat.beq (fldN N T.c'.val) 1 && [false, true].all fun u =>
    force (asetN N (T.w u).val (2 ^ pc .white T.ka)) fun N1 => [false, true].all fun v =>
      force (asetN N1 (T.b v).val (2 ^ pc .black T.kc)) fun N2 => safeN K N2

theorem pow_pc_lt (c : Color) (k : Kind) : 2 ^ pc c k < 2 ^ 16 :=
  Nat.pow_lt_pow_right (by decide) (pc_lt c k)

theorem safeTN_sound {K : Ks} {T : Tm} {N : Nat} (h : safeTN K T N = true) :
    safeT T (ofN N) = true := by
  simp only [safeTN, Bool.and_eq_true, List.all_eq_true, force_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  simp only [safeT, Bool.and_eq_true, List.all_eq_true, beq_iff_eq]
  refine ⟨⟨⟨⟨Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2⟩, Nat.eq_of_beq_eq_true h3⟩,
    Nat.eq_of_beq_eq_true h4⟩, fun u hu v hv => ?_⟩
  have := safeN_sound (h5 u hu v hv)
  rwa [ofN_aset _ _ (pow_pc_lt _ _), ofN_aset _ _ (pow_pc_lt _ _)] at this

/-! ## Paths -/

noncomputable def goN (K : Ks) (T : Tm) (N : Nat) (p : Piece) (x : Sq) (l : List Sq) : Bool :=
  List.rec (motive := fun _ => Sq → Bool) (fun _ => true) (fun y _ ih x =>
    Nat.beq (fldN N y.val) 1 && !T.sq y &&
    (force (asetN N y.val (2 ^ cod (some p))) fun N1 => safeTN K T N1) &&
    geo (emp T (ofN N) x y) p.color p.kind x y none &&
    geo (emp T (ofN N) x y) p.color p.kind y x none && ih y) l x

theorem pow_cod_lt (p : Piece) : 2 ^ cod (some p) < 2 ^ 16 :=
  Nat.pow_lt_pow_right (by decide) (Nat.lt_trans (cod_lt _) (by decide))

theorem goN_sound {K : Ks} {T : Tm} {N : Nat} {p : Piece} : ∀ {l : List Sq} {x : Sq},
    goN K T N p x l = true → goB T (ofN N) p x l = true
  | [], _, _ => rfl
  | y :: l, x, h => by
    have e : goN K T N p x (y :: l) = (Nat.beq (fldN N y.val) 1 && !T.sq y &&
      (force (asetN N y.val (2 ^ cod (some p))) fun N1 => safeTN K T N1) &&
      geo (emp T (ofN N) x y) p.color p.kind x y none &&
      geo (emp T (ofN N) x y) p.color p.kind y x none && goN K T N p y l) := rfl
    rw [e] at h
    simp only [Bool.and_eq_true, force_eq] at h
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
    have h3 := safeTN_sound h3
    rw [ofN_aset _ _ (pow_cod_lt _)] at h3
    simp only [goB, Bool.and_eq_true, beq_iff_eq]
    exact ⟨⟨⟨⟨⟨Nat.eq_of_beq_eq_true h1, h2⟩, h3⟩, h4⟩, h5⟩, goN_sound h6⟩

/-! ## The checks of a frame -/

/-- The packed board without the men of tempo. -/
noncomputable def atN (N0 : Nat) (T : Tm) : Nat := azN N0 [T.a, T.a', T.c, T.c']

theorem ofN_at {A0 : Abs} {N0 : Nat} (h : ofN N0 = A0) (T : Tm) : ofN (atN N0 T) = AT A0 T := by
  rw [atN, ofN_az, h]
  funext s
  simp only [Az, AT, Tm.sq, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_assoc]

theorem Az_ext {A : Abs} {Z Z' : List Sq} (h : ∀ s, s ∈ Z ↔ s ∈ Z') : Az A Z = Az A Z' := by
  funext s
  simp only [Az, List.contains_eq_mem, h s]

theorem Az_az {A : Abs} (Z Z' : List Sq) : Az (Az A Z) Z' = Az A (Z' ++ Z) := by
  funext s
  simp only [Az, List.contains_eq_mem, List.mem_append, decide_eq_true_eq]
  by_cases h1 : s ∈ Z' <;> by_cases h2 : s ∈ Z <;> simp [h1, h2]

/-- `NE`: the packed board with the squares `Em` empty. -/
noncomputable def outN (K : Ks) (G : Geo) (T : Tm) (NE : Nat) (e : Sq) (p : Piece) (o : Out) : Bool :=
  zB G.ns o.v o.Z && o.Z.contains (lastD e o.path) &&
  (!isB (some p) || dk e == dk (lastD e o.path)) &&
  force (azN NE (e :: o.Z)) fun N => goN K T N p e o.path

theorem outN_sound {K : Ks} {G : Geo} {T : Tm} {NE : Nat} {Em : List Sq} {e : Sq} {p : Piece} {o : Out}
    (hE : ofN NE = Az (AT G.A0 T) Em) (h : outN K G T NE e p o = true) :
    outB G T Em e p o = true := by
  simp only [outN, Bool.and_eq_true, force_eq] at h
  simp only [outB, Bool.and_eq_true]
  refine ⟨h.1, ?_⟩
  have := goN_sound h.2
  rw [ofN_az, hE, Az_az] at this
  rw [Az_ext (Z' := (e :: o.Z) ++ Em)]
  · exact this
  · intro s; simp only [List.mem_cons, List.mem_append]
    constructor
    · rintro (h | h | h)
      · exact .inl (.inl h)
      · exact .inr h
      · exact .inl (.inr h)
    · rintro ((h | h) | h)
      · exact .inl h
      · exact .inr (.inr h)
      · exact .inr (.inl h)

noncomputable def absN (K : Ks) (G : Geo) (T : Tm) (tb : Sq → Nat → Out) (es : List Sq) : Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun _ => true) (fun e _ ih NE =>
    !(reg G.ns).contains e && (e == T.a' || e == T.c' ||
      (!T.sq e && force (G.A0 e) fun m => Nat.beq (Nat.land m 1) 1 && (List.range 13).all fun j =>
        Nat.beq j 0 || !Nat.testBit m j || (okK (pce j).kind && outN K G T NE e (pce j) (tb e j)))) &&
    force (asetN NE e.val 1) ih) es

theorem absN_sound {K : Ks} {G : Geo} {T : Tm} {tb : Sq → Nat → Out} : ∀ {es Em : List Sq} {NE : Nat},
    ofN NE = Az (AT G.A0 T) Em → absN K G T tb es NE = true → absB G T tb Em es = true
  | [], _, _, _, _ => rfl
  | e :: es, Em, NE, hE, h => by
    have e0 : absN K G T tb (e :: es) NE = (!(reg G.ns).contains e && (e == T.a' || e == T.c' ||
      (!T.sq e && force (G.A0 e) fun m => Nat.beq (Nat.land m 1) 1 && (List.range 13).all fun j =>
        Nat.beq j 0 || !Nat.testBit m j || (okK (pce j).kind && outN K G T NE e (pce j) (tb e j)))) &&
      force (asetN NE e.val 1) (absN K G T tb es)) := rfl
    rw [e0] at h
    simp only [Bool.and_eq_true, force_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    simp only [absB, Bool.and_eq_true]
    refine ⟨⟨h1, ?_⟩, absN_sound (Em := e :: Em) ?_ h3⟩
    · simp only [Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true] at h2 ⊢
      refine h2.imp id fun h2 => ⟨⟨h2.1, ?_⟩, fun j hj => ?_⟩
      · have := Nat.eq_of_beq_eq_true h2.2.1
        rw [show Nat.land (G.A0 e) 1 = G.A0 e % 2 from Nat.and_one_is_mod _] at this
        rw [this]; rfl
      · exact (h2.2.2 j hj).imp id fun h => ⟨h.1, outN_sound hE h.2⟩
    · rw [ofN_aset _ _ (by decide), hE]
      funext s
      simp only [aset, Az, List.contains_cons]
      by_cases h : s = e
      · subst h; simp
      · simp [h]

noncomputable def exN (K : Ks) (G : Geo) (T : Tm) (Em : List Sq) (NE : Nat) (s : Sq) (J : Piece)
    (d : Exd) : Bool :=
  (fun st => zB G.ns d.v (d.y :: d.Z) && !T.sq s && !T.sq st && !(reg G.ns).contains s &&
    !Em.contains s && (st == d.y || Em.contains st) && okK J.kind && (G.A0 s).testBit (cod (some J)) &&
    (!isB (some J) || (dk d.y == dk st && dk st == dk s)) && lastD st d.p3 == s &&
    force (azN NE (d.y :: d.Z)) fun N => goN K T N J d.y d.p1 &&
      (force (asetN N st.val (2 ^ cod (some J))) fun N1 => safeTN K T N1) &&
      force (asetN (asetN N s.val 1) st.val (2 ^ cod (some J))) fun N2 =>
      force (azN N [st, s]) fun N3 =>
      (List.range 13).all fun j => !(G.A0 s).testBit j || j == cod (some J) ||
        (j != 0 && okK (pce j).kind && (fun l =>
          (d.y :: d.Z).contains l && l != st && (!isB (some (pce j)) || dk s == dk l) &&
          goN K T N2 (pce j) s (d.p2 j) &&
          (force (asetN N2 l.val (2 ^ j)) fun N4 => safeTN K T N4) &&
          force (asetN N3 l.val (2 ^ j)) fun N5 => goN K T N5 J st d.p3) (lastD s (d.p2 j))))
    (lastD d.y d.p1)

theorem exN_sound {K : Ks} {G : Geo} {T : Tm} {NE : Nat} {Em : List Sq} {s : Sq} {J : Piece} {d : Exd}
    (hE : ofN NE = Az (AT G.A0 T) Em) (h : exN K G T Em NE s J d = true) :
    exB G T Em s J d = true := by
  simp only [exN, Bool.and_eq_true, force_eq, List.all_eq_true] at h
  obtain ⟨h1, ⟨h2, h3⟩, h4⟩ := h
  have e1 : ofN (azN NE (d.y :: d.Z)) = Az (AT G.A0 T) (d.y :: (Em ++ d.Z)) := by
    rw [ofN_az, hE, Az_az]
    apply Az_ext
    intro s; simp only [List.mem_cons, List.mem_append]
    constructor
    · rintro ((h | h) | h)
      · exact .inl h
      · exact .inr (.inr h)
      · exact .inr (.inl h)
    · rintro (h | h | h)
      · exact .inl (.inl h)
      · exact .inr h
      · exact .inl (.inr h)
  have e2 : aset (Az (AT G.A0 T) (d.y :: (Em ++ d.Z))) s 1 =
      Az (AT G.A0 T) (s :: d.y :: (Em ++ d.Z)) := by
    funext t
    simp only [aset, Az, List.contains_cons]
    by_cases h : t = s
    · subst h; simp
    · simp [h]
  have e3 : ofN (azN (azN NE (d.y :: d.Z)) [lastD d.y d.p1, s]) =
      Az (AT G.A0 T) (lastD d.y d.p1 :: s :: d.y :: (Em ++ d.Z)) := by
    rw [ofN_az, e1, Az_az]; rfl
  simp only [exB, Bool.and_eq_true, List.all_eq_true]
  have g2 := goN_sound h2
  have g3 := safeTN_sound h3
  rw [e1] at g2
  rw [ofN_aset _ _ (pow_cod_lt _), e1] at g3
  refine ⟨⟨⟨h1, g2⟩, g3⟩, fun j hj => ?_⟩
  have h5 := h4 j hj
  have hj16 : 2 ^ j < 2 ^ 16 := Nat.pow_lt_pow_right (by decide)
    (Nat.lt_trans (List.mem_range.mp hj) (by decide))
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h5 ⊢
  refine h5.imp id fun h5 => ⟨h5.1, ?_⟩
  obtain ⟨⟨⟨h6, h7⟩, h8⟩, h9⟩ := h5.2
  have g7 := goN_sound h7
  have g8 := safeTN_sound h8
  have g9 := goN_sound h9
  rw [ofN_aset _ _ (pow_cod_lt _), ofN_aset _ _ (by decide), e1, e2] at g7
  rw [ofN_aset _ _ hj16, ofN_aset _ _ (pow_cod_lt _), ofN_aset _ _ (by decide), e1, e2] at g8
  rw [ofN_aset _ _ hj16, e3] at g9
  exact ⟨⟨⟨h6, g7⟩, g8⟩, g9⟩

/-- The parts of the check for one choice of the tempo men. -/
theorem ckT_of {f : Frame} {t : Tabs} {i j : Bool} {kw kb : Kind} {K : Ks} {N0 NT NE : Nat}
    (h0 : ofN N0 = f.G.A0) (hT : atN N0 (f.tm i kw j kb) = NT) (hE : azN NT f.G.ex = NE)
    (h1 : ((f.tm i kw j kb).ok && safeTN K (f.tm i kw j kb) NT &&
      (reg f.G.ns).all fun s => Nat.beq (fldN NT s.val) FULL && Nat.beq (fldN N0 s.val) FULL) = true)
    (h2 : absN K f.G (f.tm i kw j kb) (t.out (f.tm i kw j kb)) f.G.ex NT = true)
    (h3 : ((pcs .white).all fun J => exN K f.G (f.tm i kw j kb) f.G.ex NE (if i then f.w1 else f.w2) J
      (t.xd (f.tm i kw j kb) (if i then f.w1 else f.w2))) = true)
    (h4 : ((pcs .black).all fun J => exN K f.G (f.tm i kw j kb) f.G.ex NE (if j then f.b1 else f.b2) J
      (t.xd (f.tm i kw j kb) (if j then f.b1 else f.b2))) = true)
    (h5 : exN K f.G (f.tm i kw j kb) f.G.ex NE f.wd ⟨.white, .bishop⟩
      (t.xd (f.tm i kw j kb) f.wd) = true)
    (h6 : exN K f.G (f.tm i kw j kb) f.G.ex NE f.bd ⟨.black, .bishop⟩
      (t.xd (f.tm i kw j kb) f.bd) = true) : f.ckT t i kw j kb = true := by
  have e1 : ofN NT = AT f.G.A0 (f.tm i kw j kb) := by rw [← hT]; exact ofN_at h0 _
  have e2 : ofN NE = Az (AT f.G.A0 (f.tm i kw j kb)) f.G.ex := by rw [← hE, ofN_az, e1]
  simp only [Frame.ckT, Bool.and_eq_true, tmB, List.all_eq_true] at h1 h3 h4 ⊢
  refine ⟨⟨⟨⟨⟨⟨⟨h1.1.1, ?_⟩, fun s hs => ⟨?_, ?_⟩⟩, absN_sound ?_ h2⟩, fun J hJ =>
    exN_sound e2 (h3 J hJ)⟩, fun J hJ => exN_sound e2 (h4 J hJ)⟩, exN_sound e2 h5⟩, exN_sound e2 h6⟩
  · rw [← e1]; exact safeTN_sound h1.1.2
  · rw [← e1]; exact h1.2 s hs |>.1
  · rw [← h0]; exact (h1.2 s hs).2
  · rw [e1]; funext s; simp [Az]

end Chess.WonRegion
