import ChessBound.WalCanon
import ChessBound.RegFast

/-!
# Fast checks for frames with walls

A tempo man is a rook or a queen; one check with both possible contents serves for all kinds.
-/

namespace Chess.RegW
open Chess.Low Chess.Reg

/-- The set of a rook and a queen. -/
def rq (c : Color) : Nat := match c with | .white => 48 | .black => 3072

/-- `T'` has the squares of `T`, and its men are rooks or queens. -/
structure Km (T T' : Tm) : Prop where
  a : T'.a = T.a
  a1 : T'.a' = T.a'
  c : T'.c = T.c
  c1 : T'.c' = T.c'
  ka : T'.ka = .rook ∨ T'.ka = .queen
  kc : T'.kc = .rook ∨ T'.kc = .queen

theorem Km.sq {T T' : Tm} (h : Km T T') (s : Sq) : T'.sq s = T.sq s := by
  simp only [Tm.sq, h.a, h.a1, h.c, h.c1]
theorem Km.at {T T' : Tm} (h : Km T T') (A : Abs) : AT A T' = AT A T := by
  funext s; simp only [AT, h.sq]
theorem Km.w {T T' : Tm} (h : Km T T') (u : Bool) : T'.w u = T.w u := by cases u <;> simp [Tm.w, h.a, h.a1]
theorem Km.b {T T' : Tm} (h : Km T T') (u : Bool) : T'.b u = T.b u := by cases u <;> simp [Tm.b, h.c, h.c1]

theorem and_mono {x x' bad : Nat} (h : ∀ j, x.testBit j = true → x'.testBit j = true) (h' : (x' &&& bad) = 0) :
    (x &&& bad) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, Nat.zero_testBit]
  cases hx : x.testBit j with
  | false => rfl
  | true =>
    have := congrArg (fun n => n.testBit j) h'
    simpa [Nat.testBit_and, h j hx] using this

theorem line_mono {A A' : Abs} (h : ∀ s j, (A s).testBit j = true → (A' s).testBit j = true) {bad : Nat} :
    ∀ {l : List Sq}, lineOK A' bad l = true → lineOK A bad l = true
  | [], _ => rfl
  | s :: l, h' => by
    simp only [lineOK, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at h' ⊢
    refine ⟨and_mono (h s) h'.1, ?_⟩
    rcases h'.2 with h2 | h2
    · left
      have h3 : (A' s).testBit 0 = false := by simp [Nat.testBit_zero, h2]
      have h4 : (A s).testBit 0 = false := by
        cases h5 : (A s).testBit 0 with
        | false => rfl
        | true => rw [h s 0 h5] at h3; cases h3
      rw [Nat.testBit_zero, decide_eq_false_iff_not] at h4; omega
    · exact .inr (line_mono h h2)

theorem calm_mono {A A' : Abs} (h : ∀ s j, (A s).testBit j = true → (A' s).testBit j = true) {c : Color} {t : Sq}
    (h' : calmA A' c t = true) : calmA A c t = true := by
  have e : ∀ s j, (!(A' s).testBit j) = true → (!(A s).testBit j) = true := by
    intro s j h1
    cases h2 : (A s).testBit j with
    | false => rfl
    | true => rw [h s j h2] at h1; cases h1
  have o : ∀ (ds : List (Int × Int)) (j : Nat), (ds.all fun d => (shift t d).all fun s => !(A' s).testBit j) = true →
      (ds.all fun d => (shift t d).all fun s => !(A s).testBit j) = true := by
    intro ds j h1
    rw [List.all_eq_true] at h1 ⊢
    intro d hd
    have := h1 d hd
    cases hs : shift t d with
    | none => rfl
    | some s => rw [hs] at this; exact e s j this
  simp only [calmA, Bool.and_eq_true] at h' ⊢
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h'
  refine ⟨⟨⟨⟨o _ _ h1, o _ _ h2⟩, o _ _ h3⟩, ?_⟩, ?_⟩
  · rw [List.all_eq_true] at h4 ⊢; exact fun d hd => line_mono h (h4 d hd)
  · rw [List.all_eq_true] at h5 ⊢; exact fun d hd => line_mono h (h5 d hd)

theorem safe_mono {A A' : Abs} (h : ∀ s j, (A s).testBit j = true → (A' s).testBit j = true)
    (h' : safeA A' = true) : safeA A = true := by
  simp only [safeA, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h' ⊢
  intro c hc s hs
  rcases h' c hc s hs with h1 | h1
  · left
    cases h2 : (A s).testBit (pc c .king) with
    | false => rfl
    | true => rw [h s _ h2] at h1; cases h1
  · exact .inr (calm_mono h h1)

noncomputable def safeTM (K : Ks) (T : Tm) (N : Nat) : Bool :=
  Nat.beq (fldN N T.a.val) 1 && Nat.beq (fldN N T.a'.val) 1 && Nat.beq (fldN N T.c.val) 1 &&
  Nat.beq (fldN N T.c'.val) 1 && [false, true].all fun u =>
    force (asetN N (T.w u).val 48) fun N1 => [false, true].all fun v =>
      force (asetN N1 (T.b v).val 3072) fun N2 => safeN K N2

theorem safeTM_sound {K : Ks} {T T' : Tm} (hK : Km T T') {N : Nat} (h : safeTM K T N = true) :
    safeT T' (ofN N) = true := by
  simp only [safeTM, Bool.and_eq_true, List.all_eq_true, force_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  simp only [safeT, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, hK.a, hK.a1, hK.c, hK.c1]
  refine ⟨⟨⟨⟨Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2⟩, Nat.eq_of_beq_eq_true h3⟩,
    Nat.eq_of_beq_eq_true h4⟩, fun u hu v hv => ?_⟩
  have := safeN_sound (h5 u hu v hv)
  rw [ofN_aset _ _ (by decide), ofN_aset _ _ (by decide)] at this
  refine safe_mono ?_ this
  have ew : ∀ j, (2 ^ pc .white T'.ka).testBit j = true → (48 : Nat).testBit j = true := by
    intro j hj
    rcases hK.ka with e | e <;> rw [e] at hj <;> rw [Nat.testBit_two_pow, decide_eq_true_eq] at hj <;>
      subst hj <;> decide
  have eb : ∀ j, (2 ^ pc .black T'.kc).testBit j = true → (3072 : Nat).testBit j = true := by
    intro j hj
    rcases hK.kc with e | e <;> rw [e] at hj <;> rw [Nat.testBit_two_pow, decide_eq_true_eq] at hj <;>
      subst hj <;> decide
  intro s j
  simp only [putA, aset, hK.w, hK.b]
  split
  · exact eb j
  · split
    · exact ew j
    · exact id

noncomputable def goM (K : Ks) (T : Tm) (N : Nat) (p : Piece) (x : Sq) (l : List Sq) : Bool :=
  List.rec (motive := fun _ => Sq → Bool) (fun _ => true) (fun y _ ih x =>
    Nat.beq (fldN N y.val) 1 && !T.sq y &&
    (force (asetN N y.val (2 ^ cod (some p))) fun N1 => safeTM K T N1) &&
    geo (emp T (ofN N) x y) p.color p.kind x y none &&
    geo (emp T (ofN N) x y) p.color p.kind y x none && ih y) l x

theorem goM_sound {K : Ks} {T T' : Tm} (hK : Km T T') {N : Nat} {p : Piece} : ∀ {l : List Sq} {x : Sq},
    goM K T N p x l = true → goB T' (ofN N) p x l = true
  | [], _, _ => rfl
  | y :: l, x, h => by
    have e : goM K T N p x (y :: l) = (Nat.beq (fldN N y.val) 1 && !T.sq y &&
      (force (asetN N y.val (2 ^ cod (some p))) fun N1 => safeTM K T N1) &&
      geo (emp T (ofN N) x y) p.color p.kind x y none &&
      geo (emp T (ofN N) x y) p.color p.kind y x none && goM K T N p y l) := rfl
    have em : emp T' = emp T := by funext A x y s; simp only [emp, hK.sq]
    rw [e] at h
    simp only [Bool.and_eq_true, force_eq] at h
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
    have h3 := safeTM_sound hK h3
    rw [ofN_aset _ _ (pow_cod_lt _)] at h3
    simp only [goB, Bool.and_eq_true, beq_iff_eq, hK.sq, em]
    exact ⟨⟨⟨⟨⟨Nat.eq_of_beq_eq_true h1, h2⟩, h3⟩, h4⟩, h5⟩, goM_sound hK h6⟩

/-- `NE`: the packed board with the squares `Em` empty. -/
noncomputable def outM (K : Ks) (G : Geo) (T : Tm) (NE : Nat) (e : Sq) (p : Piece) (o : Out) : Bool :=
  zB (wlG G) G.ns o.v o.Z && o.Z.contains (lastD e o.path) &&
  (!isB (some p) || dk e == dk (lastD e o.path)) &&
  force (azN NE (e :: o.Z)) fun N => goM K T N p e o.path

theorem outM_sound {K : Ks} {G : Geo} {T T' : Tm} (hK : Km T T') {NE : Nat} {Em : List Sq} {e : Sq} {p : Piece} {o : Out}
    (hE : ofN NE = Az (AT G.A0 T) Em) (h : outM K G T NE e p o = true) :
    outB G T' Em e p o = true := by
  simp only [outM, Bool.and_eq_true, force_eq] at h
  simp only [outB, Bool.and_eq_true, hK.at]
  refine ⟨h.1, ?_⟩
  have := goM_sound hK h.2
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

noncomputable def absM (K : Ks) (G : Geo) (T : Tm) (tb : Sq → Nat → Out) (es : List Sq) : Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun _ => true) (fun e _ ih NE =>
    !(reg G.ns).contains e && (e == T.a' || e == T.c' ||
      (!T.sq e && force (G.A0 e) fun m => Nat.beq (Nat.land m 1) 1 && (List.range 13).all fun j =>
        Nat.beq j 0 || !Nat.testBit m j || (okK (pce j).kind && outM K G T NE e (pce j) (tb e j)))) &&
    force (asetN NE e.val 1) ih) es

theorem absM_sound {K : Ks} {G : Geo} {T T' : Tm} (hK : Km T T') {tb : Sq → Nat → Out} : ∀ {es Em : List Sq} {NE : Nat},
    ofN NE = Az (AT G.A0 T) Em → absM K G T tb es NE = true → absB G T' tb Em es = true
  | [], _, _, _, _ => rfl
  | e :: es, Em, NE, hE, h => by
    have e0 : absM K G T tb (e :: es) NE = (!(reg G.ns).contains e && (e == T.a' || e == T.c' ||
      (!T.sq e && force (G.A0 e) fun m => Nat.beq (Nat.land m 1) 1 && (List.range 13).all fun j =>
        Nat.beq j 0 || !Nat.testBit m j || (okK (pce j).kind && outM K G T NE e (pce j) (tb e j)))) &&
      force (asetN NE e.val 1) (absM K G T tb es)) := rfl
    rw [e0] at h
    simp only [Bool.and_eq_true, force_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    simp only [absB, Bool.and_eq_true, hK.sq, hK.a1, hK.c1]
    refine ⟨⟨h1, ?_⟩, absM_sound hK (Em := e :: Em) ?_ h3⟩
    · simp only [Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true] at h2 ⊢
      refine h2.imp id fun h2 => ⟨⟨h2.1, ?_⟩, fun j hj => ?_⟩
      · have := Nat.eq_of_beq_eq_true h2.2.1
        rw [show Nat.land (G.A0 e) 1 = G.A0 e % 2 from Nat.and_one_is_mod _] at this
        rw [this]; rfl
      · exact (h2.2.2 j hj).imp id fun h => ⟨h.1, outM_sound hK hE h.2⟩
    · rw [ofN_aset _ _ (by decide), hE]
      funext s
      simp only [aset, Az, List.contains_cons]
      by_cases h : s = e
      · subst h; simp
      · simp [h]

noncomputable def exM (K : Ks) (G : Geo) (T : Tm) (Em : List Sq) (NE : Nat) (s : Sq) (J : Piece)
    (d : Exd) : Bool :=
  (fun st => zB (wlG G) G.ns d.v (d.y :: d.Z) && !T.sq s && !T.sq st && !(reg G.ns).contains s &&
    !Em.contains s && (st == d.y || Em.contains st) && okK J.kind && (G.A0 s).testBit (cod (some J)) &&
    (!isB (some J) || (dk d.y == dk st && dk st == dk s)) && lastD st d.p3 == s &&
    force (azN NE (d.y :: d.Z)) fun N => goM K T N J d.y d.p1 &&
      (force (asetN N st.val (2 ^ cod (some J))) fun N1 => safeTM K T N1) &&
      force (asetN (asetN N s.val 1) st.val (2 ^ cod (some J))) fun N2 =>
      force (azN N [st, s]) fun N3 =>
      (List.range 13).all fun j => !(G.A0 s).testBit j || j == cod (some J) ||
        (j != 0 && okK (pce j).kind && (fun l =>
          (d.y :: d.Z).contains l && l != st && (!isB (some (pce j)) || dk s == dk l) &&
          goM K T N2 (pce j) s (d.p2 j) &&
          (force (asetN N2 l.val (2 ^ j)) fun N4 => safeTM K T N4) &&
          force (asetN N3 l.val (2 ^ j)) fun N5 => goM K T N5 J st d.p3) (lastD s (d.p2 j))))
    (lastD d.y d.p1)

theorem exM_sound {K : Ks} {G : Geo} {T T' : Tm} (hK : Km T T') {NE : Nat} {Em : List Sq} {s : Sq} {J : Piece} {d : Exd}
    (hE : ofN NE = Az (AT G.A0 T) Em) (h : exM K G T Em NE s J d = true) :
    exB G T' Em s J d = true := by
  simp only [exM, Bool.and_eq_true, force_eq, List.all_eq_true] at h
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
  simp only [exB, Bool.and_eq_true, List.all_eq_true, hK.at, hK.sq]
  have g2 := goM_sound hK h2
  have g3 := safeTM_sound hK h3
  rw [e1] at g2
  rw [ofN_aset _ _ (pow_cod_lt _), e1] at g3
  refine ⟨⟨⟨h1, g2⟩, g3⟩, fun j hj => ?_⟩
  have h5 := h4 j hj
  have hj16 : 2 ^ j < 2 ^ 16 := Nat.pow_lt_pow_right (by decide)
    (Nat.lt_trans (List.mem_range.mp hj) (by decide))
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h5 ⊢
  refine h5.imp id fun h5 => ⟨h5.1, ?_⟩
  obtain ⟨⟨⟨h6, h7⟩, h8⟩, h9⟩ := h5.2
  have g7 := goM_sound hK h7
  have g8 := safeTM_sound hK h8
  have g9 := goM_sound hK h9
  rw [ofN_aset _ _ (pow_cod_lt _), ofN_aset _ _ (by decide), e1, e2] at g7
  rw [ofN_aset _ _ hj16, ofN_aset _ _ (pow_cod_lt _), ofN_aset _ _ (by decide), e1, e2] at g8
  rw [ofN_aset _ _ hj16, e3] at g9
  exact ⟨⟨⟨h6, g7⟩, g8⟩, g9⟩

/-- The parts of the check for one choice of the squares of the tempo men. -/
theorem ckT_of {f : Frame} {es : List Sq} {o : Sq → Nat → Out} {x : Sq → Exd} {i j : Bool} {K : Ks} {N0 NT NE : Nat}
    (hex : f.G.ex = es)
    (h0 : ofN N0 = f.G.A0) (hT : atN N0 (f.tm i .rook j .rook) = NT) (hE : azN NT es = NE)
    (h1 : ((f.tm i .rook j .rook).ok && (f.tm i .queen j .queen).ok && safeTM K (f.tm i .rook j .rook) NT &&
      (allSq.all fun s => !wlG f.G s || !(f.tm i .rook j .rook).sq s) &&
      (reg f.G.ns).all fun s => Nat.beq (fldN NT s.val) FULL && Nat.beq (fldN N0 s.val) FULL) = true)
    (h2 : absM K f.G (f.tm i .rook j .rook) o es NT = true)
    (h3 : ((pcs .white).all fun J => exM K f.G (f.tm i .rook j .rook) es NE (if i then f.w1 else f.w2) J
      (x (if i then f.w1 else f.w2))) = true)
    (h4 : ((pcs .black).all fun J => exM K f.G (f.tm i .rook j .rook) es NE (if j then f.b1 else f.b2) J
      (x (if j then f.b1 else f.b2))) = true)
    (h5 : exM K f.G (f.tm i .rook j .rook) es NE f.wd ⟨.white, .bishop⟩ (x f.wd) = true)
    (h6 : exM K f.G (f.tm i .rook j .rook) es NE f.bd ⟨.black, .bishop⟩ (x f.bd) = true)
    {kw kb : Kind} (hkw : kw = .rook ∨ kw = .queen) (hkb : kb = .rook ∨ kb = .queen) :
    ckT f ⟨fun _ => o, fun _ => x⟩ i kw j kb = true := by
  subst hex
  have hK : Km (f.tm i .rook j .rook) (f.tm i kw j kb) := ⟨rfl, rfl, rfl, rfl, hkw, hkb⟩
  have e1 : ofN NT = AT f.G.A0 (f.tm i .rook j .rook) := by rw [← hT]; exact ofN_at h0 _
  have e2 : ofN NE = Az (AT f.G.A0 (f.tm i .rook j .rook)) f.G.ex := by rw [← hE, ofN_az, e1]
  simp only [Bool.and_eq_true] at h1
  obtain ⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩ := h1
  have hok : (f.tm i kw j kb).ok = true := by
    obtain ⟨n, a1, a2, a3, a4⟩ := Tm.facts k1
    obtain ⟨-, b1, b2, b3, b4⟩ := Tm.facts k2
    simp only [Frame.tm] at n a1 a2 a3 a4 b1 b2 b3 b4
    rcases hkw with rfl | rfl <;> rcases hkb with rfl | rfl <;>
      simp only [Tm.ok, Frame.tm, a1, a2, a3, a4, b1, b2, b3, b4, Bool.and_true] <;> simpa [and_assoc] using n
  simp only [ckT, Bool.and_eq_true, tmB, List.all_eq_true] at h3 h4 k4 k5 ⊢
  refine ⟨⟨⟨⟨⟨⟨⟨⟨hok, ?_⟩, fun s hs => ?_⟩, fun s hs => ⟨?_, ?_⟩⟩, absM_sound hK ?_ h2⟩, fun J hJ =>
    exM_sound hK e2 (h3 J hJ)⟩, fun J hJ => exM_sound hK e2 (h4 J hJ)⟩, exM_sound hK e2 h5⟩, exM_sound hK e2 h6⟩
  · rw [hK.at, ← e1]; exact safeTM_sound hK k3
  · rw [hK.sq]; exact k4 s hs
  · rw [hK.at, ← e1]; exact beq_iff_eq.mpr (Nat.eq_of_beq_eq_true (k5 s hs).1)
  · rw [← h0]; exact beq_iff_eq.mpr (Nat.eq_of_beq_eq_true (k5 s hs).2)
  · rw [e1]; funext s; simp [Az]

end Chess.RegW
