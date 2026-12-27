import ChessBound.LowHop

/-!
# Placing the men next to the kings

In the first levels of the graph the six squares next to the kings are filled with men of
the same side. A king may then still be open. For each stop of a moving man the check looks
at what every square may contain and tests that no such board attacks a king.
-/

namespace Chess.Low

/-- What is known about the content of a square. -/
inductive Ab
  | emp
  | man (p : Piece)
  | may (p : Piece)
  | own (c : Color)

def Ab.fits : Ab → Option Piece → Prop
  | .emp, o => o = none
  | .man p, o => o = some p
  | .may p, o => o = none ∨ o = some p
  | .own c, o => ∃ k, o = some ⟨c, k⟩ ∧ k ≠ .king

/-- May the man `p` stand here? -/
def Ab.can : Ab → Piece → Bool
  | .emp, _ => false
  | .man q, p => q == p
  | .may q, p => q == p
  | .own c, p => c == p.color && p.kind != .king

theorem Ab.can_of {x : Ab} {o : Option Piece} {p : Piece} (h : x.fits o) (ho : o = some p) :
    x.can p = true := by
  subst ho
  cases x with
  | emp => simp [Ab.fits] at h
  | man q => simp only [Ab.fits, Option.some.injEq] at h; simp [Ab.can, h]
  | may q => simp only [Ab.fits, reduceCtorEq, Option.some.injEq, false_or] at h; simp [Ab.can, h]
  | own c =>
    obtain ⟨k, h1, h2⟩ := h
    simp only [Option.some.injEq] at h1
    simp [Ab.can, h1, h2]

/-- No man of colour `c` and kind `k` and no queen of colour `c` is first on the line. -/
def lineA (A : Sq → Ab) (c : Color) (k : Kind) : List Sq → Bool
  | [] => true
  | z :: l =>
    match A z with
    | .emp => lineA A c k l
    | .man q => !(q.color == c && (q.kind == k || q.kind == .queen))
    | .may q => !(q.color == c && (q.kind == k || q.kind == .queen)) && lineA A c k l
    | .own c' => c' != c

theorem lineA_sound {A : Sq → Ab} {b : Board} (h : ∀ z, (A z).fits (b z)) {c : Color} {k : Kind} :
    ∀ l : List Sq, lineA A c k l = true →
      firstMan b l ≠ some ⟨c, k⟩ ∧ firstMan b l ≠ some ⟨c, .queen⟩
  | [], _ => by simp [firstMan]
  | z :: l, hl => by
    have ih := lineA_sound h (c := c) (k := k) l
    have hz := h z
    simp only [lineA] at hl
    simp only [firstMan, List.findSome?_cons] at ih ⊢
    split at hl
    · rename_i e; rw [e] at hz
      simp only [Ab.fits] at hz
      rw [hz]; exact ih hl
    · rename_i q e; rw [e] at hz
      simp only [Ab.fits] at hz
      rw [hz]
      constructor <;> · intro e'; cases e'; simp at hl
    · rename_i q e; rw [e] at hz
      simp only [Ab.fits] at hz
      rw [Bool.and_eq_true] at hl
      rcases hz with hz | hz
      · rw [hz]; exact ih hl.2
      · rw [hz]
        constructor <;> · intro e'; cases e'; simp at hl
    · rename_i c' e; rw [e] at hz
      obtain ⟨k', h1, -⟩ := hz
      rw [h1]
      constructor <;> · intro e'; cases e'; simp at hl

/-- No man of colour `c` can attack the square `s`. -/
def calm (A : Sq → Ab) (c : Color) (s : Sq) : Bool :=
  (knightDirs.all fun d => (shift s d).all fun z => !(A z).can ⟨c, .knight⟩) &&
  (kingDirs.all fun d => (shift s d).all fun z => !(A z).can ⟨c, .king⟩) &&
  ([((1 : Int), -fwd c), (-1, -fwd c)].all fun d => (shift s d).all fun z => !(A z).can ⟨c, .pawn⟩) &&
  (rookDirs.all fun d => lineA A c .rook (ray s d)) &&
  bishopDirs.all fun d => lineA A c .bishop (ray s d)

theorem calm_sound {A : Sq → Ab} {b : Board} (h : ∀ z, (A z).fits (b z)) {c : Color} {s : Sq}
    (hc : calm A c s = true) : attacked b c s = false := by
  simp only [calm, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hc
  have st : ∀ (ds : List (Int × Int)) (k : Kind),
      (ds.all fun d => (shift s d).all fun z => !(A z).can ⟨c, k⟩) = true →
      (ds.any fun d => (shift s d).any fun z => b z == some ⟨c, k⟩) = false := by
    intro ds k hd
    simp only [List.all_eq_true] at hd
    simp only [List.any_eq_false]
    intro d hdm
    have := hd d hdm
    cases hs : shift s d with
    | none => simp
    | some z =>
      rw [hs] at this
      simp only [Option.all_some, Bool.not_eq_true'] at this
      simp only [Option.any_some, beq_iff_eq]
      intro e
      rw [Ab.can_of (h z) e] at this; cases this
  have sl : ∀ (ds : List (Int × Int)) (k : Kind),
      (ds.all fun d => lineA A c k (ray s d)) = true →
      (ds.any fun d => firstMan b (ray s d) == some ⟨c, k⟩ ||
        firstMan b (ray s d) == some ⟨c, .queen⟩) = false := by
    intro ds k hd
    simp only [List.all_eq_true] at hd
    simp only [List.any_eq_false]
    intro d hdm
    have := lineA_sound h _ (hd d hdm)
    simp [this.1, this.2]
  simp only [attacked, st _ _ h1, st _ _ h2, st _ _ h3, sl _ _ h4, sl _ _ h5, Bool.or_false]

/-- The kings on h1 and a8 are not attacked, and there are no other kings. -/
def calmK (A : Sq → Ab) : Bool :=
  calm A .black 7 && calm A .white 56 &&
  allSq.all fun z => (z == 7 || !(A z).can ⟨.white, .king⟩) &&
    (z == 56 || !(A z).can ⟨.black, .king⟩)

theorem calmK_sound {A : Sq → Ab} {b : Board} (h : ∀ z, (A z).fits (b z)) (hc : calmK A = true)
    (c : Color) : kingSafe b c = true := by
  simp only [calmK, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true'] at hc
  obtain ⟨⟨h1, h2⟩, h3⟩ := hc
  cases c
  · refine kingSafe_of b .white 7 (fun t ht => ?_) (calm_sound h h1)
    refine (h3 t (by simp [allSq])).1.resolve_right fun e => ?_
    rw [Ab.can_of (h t) ht] at e; cases e
  · refine kingSafe_of b .black 56 (fun t ht => ?_) (calm_sound h h2)
    refine (h3 t (by simp [allSq])).2.resolve_right fun e => ?_
    rw [Ab.can_of (h t) ht] at e; cases e

/-! ## The boards of the first levels -/

def side (z : Sq) : Color := if z.val < 32 then .white else .black

/-- The kings are at home and the squares in `F` hold men of the side of the king. -/
structure Box (F : List Sq) (b : Board) : Prop where
  wk : b 7 = some ⟨.white, .king⟩
  bk : b 56 = some ⟨.black, .king⟩
  own : ∀ z ∈ F, ∃ k, b z = some ⟨side z, k⟩ ∧ k ≠ .king

/-- What is known during a hop, without the moving man. -/
def around (T : Tmp) (K : List Tok) (F : List Sq) (h : Hop) (i : Nat) (z : Sq) : Ab :=
  if z == 7 then .man ⟨.white, .king⟩
  else if z == 56 then .man ⟨.black, .king⟩
  else if F.contains z then .own (side z)
  else if z == T.a || z == T.a' then .may ⟨.white, .rook⟩
  else if z == T.c || z == T.c' then .may ⟨.black, .rook⟩
  else match K.find? fun k => k.pos == z with
    | none => .emp
    | some k =>
      if k.id == i then .emp
      else if h.here.testBit k.id then .man k.man
      else if h.gone.testBit k.id then .emp
      else .may k.man

/-- The man may stop on `y`. -/
def boxStop (T : Tmp) (K : List Tok) (F : List Sq) (h : Hop) (k : Tok) (kd : Kind) (y : Sq) : Bool :=
  kd != .king && calmK fun z => if z == y then .man ⟨k.man.color, kd⟩ else around T K F h k.id z

/-- In the first levels no two men have the same waiting square. -/
def apart (K : List Tok) : Bool := K.all fun k => K.all fun k' => k == k' || k.pos != k'.pos

theorem apart_find {K : List Tok} (h : apart K = true) {k : Tok} (hk : k ∈ K) :
    K.find? (fun k' => k'.pos == k.pos) = some k := by
  simp only [apart, List.all_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at h
  cases hf : K.find? fun k' => k'.pos == k.pos with
  | none => have := List.find?_eq_none.mp hf k hk; simp at this
  | some k' =>
    have h1 := List.mem_of_find?_eq_some hf
    have h2 := List.find?_some hf
    simp only [beq_iff_eq] at h2
    rcases h k hk k' h1 with e | e
    · rw [e]
    · exact (e h2.symm).elim

theorem apart_cont {K : List Tok} (h : apart K = true) (U : Nat) (z : Sq) :
    cont K U z = match K.find? fun k => k.pos == z with
      | some k => if U.testBit k.id then some k.man else none
      | none => none := by
  cases hf : K.find? fun k => k.pos == z with
  | none =>
    have := List.find?_eq_none.mp hf
    exact cont_none fun k hk hz => by have := this k hk; simp [hz] at this
  | some k =>
    have h1 := List.mem_of_find?_eq_some hf
    have h2 := List.find?_some hf
    simp only [beq_iff_eq] at h2
    subst h2
    simp only
    have hu : ∀ k' ∈ K, k'.pos = k.pos → k' = k := by
      intro k' hk' e
      have := apart_find h hk'
      rw [e, apart_find h h1] at this
      exact (Option.some.inj this).symm
    split
    · rename_i hb
      simp only [cont]
      cases hf' : K.find? fun k' => U.testBit k'.id && k'.pos == k.pos with
      | none => have := List.find?_eq_none.mp hf' k h1; simp [hb] at this
      | some k' =>
        have h3 := List.mem_of_find?_eq_some hf'
        have h4 := List.find?_some hf'
        simp only [Bool.and_eq_true, beq_iff_eq] at h4
        rw [hu k' h3 h4.2]; rfl
    · rename_i hb
      exact cont_none fun k' hk' e => by rw [hu k' hk' e]; simpa using hb

/-- Every square holds a king, is filled, belongs to a tempo rook or is not yet decided. -/
def coverOK (T : Tmp) (F l : List Sq) : Bool :=
  (allSq.all fun z => z == 7 || z == 56 || F.contains z || T.sq z || (rem l).testBit z.val) &&
  l.all fun z => z != 7 && z != 56 && !F.contains z

def boxOK (T : Tmp) (K : List Tok) (F : List Sq) (t : Sq) (l : List Sq) (a : Piece) (h : Hop) :
    Bool :=
  a.color == side t && apart K && wayOK K t l a (boxStop T K F) h

theorem works_box {T : Tmp} (hT : T.ok = true) {K : List Tok} (hK : toksOK T K = true)
    {F : List Sq} {t : Sq} {l : List Sq} (tt : T.sq t = false) (tl : t ∉ l)
    (hl : ∀ z ∈ l, T.sq z = false) (hc : coverOK T F (t :: l) = true) {a : Piece} {h : Hop}
    (hav : T.av t = true → a ≠ ⟨.white, .rook⟩)
    (hw : boxOK T K F t l a h = true) : Works (Box F) (Box (t :: F)) T K t l a h := by
  simp only [boxOK, Bool.and_eq_true, beq_iff_eq] at hw
  obtain ⟨⟨hside, hap⟩, hw⟩ := hw
  simp only [coverOK, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq,
    bne_iff_ne, Bool.not_eq_true'] at hc
  obtain ⟨hc1, hc2⟩ := hc
  refine deliver hT hK tt tl hl hav hw ?_
  intro k hkK U b hI hbt hU hbs hpos hcol
  have hbit : ∀ i, (U &&& (h.gone ||| h.here ||| 2 ^ k.id)).testBit i =
      (h.here ||| 2 ^ k.id).testBit i := fun i => by rw [hU]
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow] at hbit
  constructor
  · intro kd y hy h0 hs
    simp only [boxStop, Bool.and_eq_true] at hs
    intro u v c
    refine calmK_sound (fun z => ?_) hs.2 c
    have ty : T.sq y = false := by
      rcases hy with rfl | hy
      · exact tt
      · exact hl y hy
    have hyu := sq_ne (T.w_sq u) ty
    have hyv := sq_ne (T.b_sq v) ty
    by_cases hzy : z = y
    · subst hzy
      simp only [beq_self_eq_true, ite_true, Ab.fits]
      simp [put, setSq, hyu, hyv, hcol]
    · have hzy' : (z == y) = false := by simp [hzy]
      simp only [hzy', Bool.false_eq_true, ite_false]
      by_cases hzT : T.sq z = true
      · -- a square of the tempo rooks
        have hbz := hI.free z hzT
        have h7 : z ≠ 7 := by rintro rfl; rw [hI.safe.wk] at hbz; cases hbz
        have h8 : z ≠ 56 := by rintro rfl; rw [hI.safe.bk] at hbz; cases hbz
        have hF : F.contains z = false := by
          cases hh : F.contains z with
          | false => rfl
          | true =>
            obtain ⟨k', e, -⟩ := hI.safe.own z (by simpa using hh)
            rw [hbz] at e; cases e
        have hzk : z ≠ k.pos := by rintro rfl; rw [hbz] at hbs; cases hbs
        have ha : z ≠ T.a → z ≠ T.a' → z ≠ T.w u := by intro h1 h2; cases u <;> assumption
        have hb' : z ≠ T.c → z ≠ T.c' → z ≠ T.b v := by intro h1 h2; cases v <;> assumption
        obtain ⟨⟨n1, n2, n3, n4, n5, n6⟩, -⟩ := T.facts hT
        have hz4 : z = T.a ∨ z = T.a' ∨ z = T.c ∨ z = T.c' := by
          simpa [Tmp.sq, or_assoc] using hzT
        have b7 : (z == 7) = false := by simp [h7]
        have b8 : (z == 56) = false := by simp [h8]
        unfold around
        simp only [b7, b8, hF, ite_false, Bool.false_eq_true]
        by_cases hza : (z == T.a || z == T.a') = true
        · simp only [hza, ite_true, Ab.fits]
          have hne : z ≠ T.b v := by
            simp only [Bool.or_eq_true, beq_iff_eq] at hza
            rcases hza with rfl | rfl <;> cases v <;> assumption
          by_cases e : z = T.w u
          · right; simp [put, setSq, hne, ← e]
          · left; simp [put, setSq, hne, e, hzy, hzk, hbz]
        · have hza' := hza
          simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hza'
          have hzc : (z == T.c || z == T.c') = true := by
            rcases hz4 with e | e | e | e
            · exact (hza'.1 e).elim
            · exact (hza'.2 e).elim
            · simp [e]
            · simp [e]
          simp only [hza, hzc, ite_true, Ab.fits, Bool.false_eq_true, ite_false]
          have hne := ha hza'.1 hza'.2
          by_cases e : z = T.b v
          · right; simp [put, setSq, ← e]
          · left; simp [put, setSq, hne, e, hzy, hzk, hbz]
      · have hzT : T.sq z = false := by simpa using hzT
        have hzu := sq_ne (T.w_sq u) hzT
        have hzv := sq_ne (T.b_sq v) hzT
        have e1 : put (setSq (setSq b k.pos none) y (some ⟨a.color, kd⟩)) (T.w u) (T.b v) z =
            if z = k.pos then none else b z := by
          simp [put, setSq, hzu, hzv, hzy]
        rw [e1]
        have hzT' := hzT
        simp only [Tmp.sq, Bool.or_eq_false_iff] at hzT'
        obtain ⟨⟨⟨t1, t2⟩, t3⟩, t4⟩ := hzT'
        have hkl := hc2 k.pos (List.mem_cons_of_mem _ hpos)
        unfold around
        by_cases h7 : z = 7
        · subst h7; simp [Ne.symm hkl.1.1, hI.safe.wk, Ab.fits]
        by_cases h8 : z = 56
        · subst h8; simp [Ne.symm hkl.1.2, hI.safe.bk, Ab.fits]
        have b7 : (z == 7) = false := by simp [h7]
        have b8 : (z == 56) = false := by simp [h8]
        cases hF : F.contains z with
        | true =>
          obtain ⟨k', e, hk'⟩ := hI.safe.own z (by simpa using hF)
          have hzk : z ≠ k.pos := by rintro rfl; rw [hkl.2] at hF; cases hF
          simp only [b7, b8, ite_true, ite_false, Bool.false_eq_true, hzk, Ab.fits]
          exact ⟨k', e, hk'⟩
        | false =>
          have hzl : z ∈ t :: l := by
            have := hc1 z (by simp [allSq])
            simp only [h7, h8, hF, hzT, Bool.false_eq_true, false_or] at this
            exact rem_mem.mp this
          simp only [b7, b8, t1, t2, t3, t4, Bool.or_self, Bool.false_eq_true, ite_false]
          by_cases hzk : z = k.pos
          · subst hzk
            rw [apart_find hap hkK]
            simp [Ab.fits]
          · simp only [hzk, ite_false]
            rw [hI.rest z hzl]
            rw [apart_cont hap]
            cases hf : K.find? fun k => k.pos == z with
            | none => simp [Ab.fits]
            | some k' =>
              have h1 := List.mem_of_find?_eq_some hf
              have h2 := List.find?_some hf
              simp only [beq_iff_eq] at h2
              have hne : k'.id ≠ k.id := by
                rcases (toks_mem hK hkK).2.2.1 k' h1 with rfl | e
                · exact (hzk h2.symm).elim
                · exact Ne.symm e
              have hb := hbit k'.id
              have hne' : (k'.id == k.id) = false := by simp [hne]
              simp only [hne', Bool.false_eq_true, ite_false]
              cases hh : h.here.testBit k'.id with
              | true =>
                simp only [hh, Bool.or_true, Bool.true_or, Bool.and_true] at hb
                simp [hb, Ab.fits]
              | false =>
                cases hg : h.gone.testBit k'.id with
                | true =>
                  have : U.testBit k'.id = false := by
                    simpa [hh, hg, Ne.symm hne] using hb
                  simp [this, Ab.fits]
                | false => cases U.testBit k'.id <;> simp [Ab.fits]
  · intro hs
    simp only [boxStop, Bool.and_eq_true, bne_iff_ne] at hs
    have hkl := hc2 k.pos (List.mem_cons_of_mem _ hpos)
    have htl := hc2 t List.mem_cons_self
    refine ⟨?_, ?_, ?_⟩
    · simp [setSq, Ne.symm hkl.1.1, Ne.symm htl.1.1, hI.safe.wk]
    · simp [setSq, Ne.symm hkl.1.2, Ne.symm htl.1.2, hI.safe.bk]
    · intro z hz
      by_cases hzt : z = t
      · subst hzt
        exact ⟨a.kind, by simp [setSq, ← hside], hs.1⟩
      · have hz : z ∈ F := (List.mem_cons.mp hz).resolve_left hzt
        have hzk : z ≠ k.pos := by
          rintro rfl
          have h := hkl.2
          rw [List.contains_iff_mem.mpr hz] at h; cases h
        simpa [setSq, hzt, hzk] using hI.safe.own z hz

/-- The end of the first levels: the kings are enclosed. -/
def closedOK (T : Tmp) (F l : List Sq) : Bool :=
  coverOK T F l && F.all boxSq && [6, 14, 15, 48, 49, 57].all F.contains

theorem box_safe {T : Tmp} {K : List Tok} (hK : toksOK T K = true) {F l : List Sq} {U : Nat}
    {b : Board} (hc : closedOK T F l = true) (hI : Inv (Box F) T K l U b) :
    Inv Safe T K l U b := by
  simp only [closedOK, coverOK, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    beq_iff_eq] at hc
  obtain ⟨⟨⟨hc1, -⟩, h2⟩, h3⟩ := hc
  have g : ∀ z, [6, 14, 15, 48, 49, 57].contains z = true → ∃ k, b z = some ⟨side z, k⟩ := by
    intro z hz
    obtain ⟨k, e, -⟩ := hI.safe.own z (by simpa using h3 z (by simpa using hz))
    exact ⟨k, e⟩
  refine ⟨⟨hI.safe.wk, g 6 rfl, g 14 rfl, g 15 rfl, hI.safe.bk, g 57 rfl, g 48 rfl, g 49 rfl,
    ?_⟩, hI.free, hI.rest, hI.reach, hI.av⟩
  intro s c k hs h7 h8
  rcases hc1 s (by simp [allSq]) with (((h | h) | h) | h) | h
  · exact (h7 h).elim
  · exact (h8 h).elim
  · have hF : s ∈ F := by simpa using h
    obtain ⟨k', e, hk'⟩ := hI.safe.own s hF
    rw [hs] at e
    simp only [Option.some.injEq, Piece.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    have hb := h2 s hF
    simp only [boxSq, Bool.or_eq_true, beq_iff_eq] at hb
    rcases hb with ((((((h | h) | h) | h) | h) | h) | h) | h <;> subst h <;> cases k <;>
      first | rfl | exact (hk' rfl).elim
  · rw [hI.free s h] at hs; cases hs
  · rw [hI.rest s (rem_mem.mp h)] at hs
    obtain ⟨k', h1, h2, h3⟩ := cont_mem hs
    have := (toks_mem hK h1).2.1
    rw [h3, h2] at this; exact this

/-- One of the first levels. The square is always filled. -/
theorem level_box {T : Tmp} (hT : T.ok = true) {K : List Tok} (hK : toksOK T K = true) {t : Sq}
    {F l : List Sq} {gs : List (Piece × List Hop)} {M ow n V E V' : Nat}
    (hl : (l.all fun z => !T.sq z) = true) (hc : coverOK T F (t :: l) = true)
    (h1 : lineOK T K K t l gs M ow = true) (h2 : tableOK K gs M ow 0 [] false n V E V' = true)
    (hw : (gs.all fun g => g.2.all (boxOK T K F t l g.1)) = true) (how : owOK K t ow = true)
    (hV : Right (Box (t :: F)) T K l V') : Right (Box F) T K (t :: l) V := by
  have h1' := h1
  simp only [lineOK, Bool.and_eq_true, Bool.not_eq_true'] at h1'
  have tt := h1'.1.1.1.1.1.1
  have tl : t ∉ l := by simpa using h1'.1.1.1.1.1.2
  simp only [List.all_eq_true, Bool.not_eq_true'] at hw hl
  simp only [owOK, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at how
  refine level hK h1 h2
    (fun g hg h hh => works_box hT hK tt tl hl hc (line_av h1 g hg) (hw g hg h hh))
    (fun _ _ _ => rfl) (fun _ h => by cases h) (fun h => by cases h) (fun _ _ => .inr rfl) ?_ hV
  intro U z hz
  apply cont_congr
  intro k hk e
  have := how k hk
  by_cases h : ow.testBit k.id = true
  · exact (hz (e ▸ (this.resolve_left (by simp [h])))).elim
  · simp only [Bool.not_eq_true] at h
    simp [Nat.testBit_xor, Nat.testBit_and, h]

end Chess.Low
