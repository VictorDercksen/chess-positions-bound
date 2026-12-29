import ChessSolve.Won.Region.RegExch

/-!
# A normal form of the men next to the kings

Two boards of the family with the same men occur together. Both are brought to a normal form:
rooks on the squares beside the kings, a bishop on the diagonal square, all other men on the
region.
-/

namespace Chess.WonRegion
open Chess.Low

variable {P : Position → Prop} {c m : Nat}

/-- The squares next to the kings. `w1`, `w2` lie beside the white king, `w1'`, `w2'` behind
them, `wd` on the diagonal; the same for Black. -/
structure Frame where
  G : Geo
  w1 : Sq
  w1' : Sq
  w2 : Sq
  w2' : Sq
  wd : Sq
  b1 : Sq
  b1' : Sq
  b2 : Sq
  b2' : Sq
  bd : Sq
  wk : Sq
  bk : Sq

def Frame.tm (f : Frame) (i : Bool) (kw : Kind) (j : Bool) (kb : Kind) : Tm where
  a := if i then f.w2 else f.w1
  a' := if i then f.w2' else f.w1'
  ka := kw
  c := if j then f.b2 else f.b1
  c' := if j then f.b2' else f.b1'
  kc := kb

def Frame.nb (f : Frame) : List Sq := [f.w1, f.w2, f.wd, f.b1, f.b2, f.bd]

/-- Tables for the moves. -/
structure Tabs where
  out : Tm → Sq → Nat → Out
  xd : Tm → Sq → Exd

def pcs (c : Color) : List Piece := [⟨c, .rook⟩, ⟨c, .queen⟩]

/-- The checks for one choice of the tempo men. -/
def Frame.ckT (f : Frame) (t : Tabs) (i : Bool) (kw : Kind) (j : Bool) (kb : Kind) : Bool :=
  let T := f.tm i kw j kb
  tmB f.G T && absB f.G T (t.out T) [] f.G.ex &&
  (pcs .white).all (fun J => exB f.G T f.G.ex (if i then f.w1 else f.w2) J
    (t.xd T (if i then f.w1 else f.w2))) &&
  (pcs .black).all (fun J => exB f.G T f.G.ex (if j then f.b1 else f.b2) J
    (t.xd T (if j then f.b1 else f.b2))) &&
  exB f.G T f.G.ex f.wd ⟨.white, .bishop⟩ (t.xd T f.wd) &&
  exB f.G T f.G.ex f.bd ⟨.black, .bishop⟩ (t.xd T f.bd)

/-- Hostile rooks and queens never stand beside a king, hostile bishops never on the diagonal. -/
def Frame.ck (f : Frame) : Bool :=
  let g := fun s j => !(f.G.A0 s).testBit j
  g f.b1 4 && g f.b1 5 && g f.b2 4 && g f.b2 5 && g f.bd 3 &&
  g f.w1 10 && g f.w1 11 && g f.w2 10 && g f.w2 11 && g f.wd 9 &&
  dk f.wd != dk f.bd && dk f.w1 != dk f.wd && dk f.w2 != dk f.wd && dk f.b1 != dk f.bd &&
  dk f.b2 != dk f.bd &&
  f.G.A0 f.wk == 2 ^ 6 && f.G.A0 f.bk == 2 ^ 12 && decide f.nb.Nodup &&
  f.nb.all (fun s => !(reg f.G.ns).contains s && !f.G.ex.contains s) &&
  f.G.ex.all (fun s => !(reg f.G.ns).contains s) &&
  f.G.ex.contains f.w1' && f.G.ex.contains f.w2' && f.G.ex.contains f.b1' && f.G.ex.contains f.b2' &&
  allSq.all fun s => (reg f.G.ns).contains s || f.G.ex.contains s || f.nb.contains s ||
    s == f.wk || s == f.bk

structure Frame.Ok (f : Frame) (t : Tabs) : Prop where
  ck : f.ck = true
  ckT : ∀ i, ∀ kw, kw = Kind.rook ∨ kw = Kind.queen → ∀ j, ∀ kb, kb = Kind.rook ∨ kb = Kind.queen →
    f.ckT t i kw j kb = true

/-- A member with the squares outside the region and the neighbours empty. -/
structure St (f : Frame) (c m : Nat) (T : Tm) (F : Board) : Prop where
  adm : Adm f.G c m T F
  ex : ∀ s, s ∈ f.G.ex → F s = none

theorem mask_ne {A : Abs} {F : Board} (h : Mem A F) {s : Sq} {p : Piece}
    (hs : (!(A s).testBit (cod (some p))) = true) : F s ≠ some p := by
  intro e
  have := h s
  rw [e] at this
  rw [this] at hs; cases hs

theorem mask_eq {A : Abs} {F : Board} (h : Mem A F) {s : Sq} {p : Piece}
    (hs : A s = 2 ^ cod (some p)) : F s = some p := by
  have := h s
  rw [hs, Nat.testBit_two_pow, decide_eq_true_eq] at this
  exact (cod_inj this).symm

/-- If there are enough men of a sort, one of them stands on the region. -/
theorem avail {f : Frame} (hf : f.ck = true) {T : Tm} {F : Board} (h : St f c m T F)
    (g : Nat → Bool) (h0 : g 0 = false) (hw : g 6 = false) (hb : g 12 = false)
    (hn : cg F g f.nb < cg F g allSq) : ∃ q, q ∈ reg f.G.ns ∧ g (ccod (F q) q) = true := by
  apply Classical.byContradiction
  intro hc
  have : cg F g allSq ≤ cg F g f.nb := by
    simp only [cg, List.countP_eq_length_filter]
    apply List.Nodup.length_le_of_subset (List.Pairwise.filter _ nodup_all)
    intro s hs
    rw [List.mem_filter] at hs ⊢
    refine ⟨?_, hs.2⟩
    simp only [Frame.ck, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hf
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, h1⟩, h2⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, h3⟩ := hf
    have h3 := h3 s hs.1
    simp only [Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq, beq_iff_eq] at h3
    rcases h3 with (((h3 | h3) | h3) | h3) | h3
    · exact absurd ⟨s, h3, hs.2⟩ hc
    · have h4 := hs.2
      rw [h.ex s h3] at h4
      have e : ccod none s = 0 := by simp [ccod, cod, isB]
      rw [e, h0] at h4; cases h4
    · exact h3
    · have h4 := hs.2
      have e : F s = some ⟨.white, .king⟩ := mask_eq h.adm.mem (by rw [h3, h1]; rfl)
      rw [e] at h4
      have e : ccod (some ⟨.white, .king⟩) s = 6 := by simp [ccod, cod, isB]
      rw [e, hw] at h4; cases h4
    · have h4 := hs.2
      have e : F s = some ⟨.black, .king⟩ := mask_eq h.adm.mem (by rw [h3, h2]; rfl)
      rw [e] at h4
      have e : ccod (some ⟨.black, .king⟩) s = 12 := by simp [ccod, cod, isB]
      rw [e, hb] at h4; cases h4
  omega

/-- The new board after an exchange on `s`. -/
def Nx (P : Position → Prop) (f : Frame) (c m : Nat) (T : Tm) (F : Board) (s : Sq) (J : Piece)
    (F1 : Board) : Prop :=
  Cf P F F1 ∧ St f c m T F1 ∧ Tot F F1 ∧ F1 s = some J ∧ ∀ t, t ∈ f.nb → t ≠ s → F1 t = F t

theorem exch' {f : Frame} (S : Setting f.G c m) (hP : QC P) {T : Tm} (hT : tmB f.G T = true)
    (hf : f.ck = true) {F : Board} (h : St f c m T F) {s : Sq} {J : Piece} {d : Exd}
    (hB : exB f.G T f.G.ex s J d = true)
    (hJ : F s = some J ∨ ∃ q, q ∈ reg f.G.ns ∧ F q = some J ∧ (isB (some J) = true → dk q = dk s)) :
    ∃ F1, Nx P f c m T F s J F1 := by
  have hck := hf
  simp only [Frame.ck, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨-, h1⟩, h2⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hf
  have hnb : ∀ s, s ∈ f.nb → s ∉ reg f.G.ns ∧ s ∉ f.G.ex := fun s hs => by simpa using h1 s hs
  have hex : ∀ s, s ∈ f.G.ex → s ∉ reg f.G.ns := fun s hs => by simpa using h2 s hs
  have hB' := hB
  simp only [exB, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
    decide_eq_false_iff_not, beq_iff_eq] at hB'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨-, k5⟩, -⟩, -⟩, -⟩, k9⟩, -⟩, -⟩, -⟩, -⟩ := hB'
  obtain ⟨F1, c1, a1, t1, e1, o1⟩ := exch S hP hT h.adm (Em := f.G.ex)
    (fun s hs => ⟨hex s hs, h.ex s hs⟩) hB (hJ.imp id fun ⟨q, h1, h2, h3⟩ => ⟨q, h1, h2, fun hj => by
      rw [hj] at k9
      simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at k9
      rw [h3 hj, k9.1, k9.2]⟩)
  refine ⟨F1, c1, ⟨a1, fun t ht => ?_⟩, t1, e1, fun t ht hts => o1 t (hnb t ht).1 hts⟩
  rw [o1 t (hex t ht) (by rintro rfl; exact k5 ht)]; exact h.ex t ht

def gO (c : Color) (j : Nat) : Bool :=
  match c with | .white => j == 4 || j == 5 | .black => j == 10 || j == 11
def gR (c : Color) (j : Nat) : Bool := match c with | .white => j == 4 | .black => j == 10
/-- Bishops of colour `c` on squares of colour `e`. -/
def gB (c : Color) (e : Bool) (j : Nat) : Bool :=
  j == (match c with | .white => 3 | .black => 9) + (if e then 0 else 16)

theorem gO_iff {c : Color} {p : Option Piece} {s : Sq} (h : gO c (ccod p s) = true) :
    p = some ⟨c, .rook⟩ ∨ p = some ⟨c, .queen⟩ := by
  rcases p with _ | ⟨c', k⟩
  · cases c <;> simp [gO, ccod, cod, isB] at h
  · cases c <;> cases c' <;> cases k <;> cases hd : dk s <;> simp [gO, ccod, cod, isB, hd] at h ⊢

theorem gR_iff {c : Color} {p : Option Piece} {s : Sq} (h : gR c (ccod p s) = true) :
    p = some ⟨c, .rook⟩ := by
  rcases p with _ | ⟨c', k⟩
  · cases c <;> simp [gR, ccod, cod, isB] at h
  · cases c <;> cases c' <;> cases k <;> cases hd : dk s <;> simp [gR, ccod, cod, isB, hd] at h ⊢

theorem gB_iff {c : Color} {e : Bool} {p : Option Piece} {s : Sq} (h : gB c e (ccod p s) = true) :
    p = some ⟨c, .bishop⟩ ∧ dk s = e := by
  rcases p with _ | ⟨c', k⟩
  · cases c <;> cases e <;> simp [gB, ccod, cod, isB] at h
  · cases c <;> cases c' <;> cases k <;> cases hd : dk s <;> cases e <;>
      simp [gB, ccod, cod, isB, hd] at h ⊢

/-- Enough men for the exchanges. -/
structure Mat (f : Frame) (F : Board) : Prop where
  o : ∀ c, 4 ≤ cg F (gO c) allSq
  r : ∀ c, 2 ≤ cg F (gR c) allSq
  bw : 1 ≤ cg F (gB .white (dk f.wd)) allSq
  bb : 1 ≤ cg F (gB .black (dk f.bd)) allSq

theorem Mat.tot {f : Frame} {F F' : Board} (h : Mat f F) (t : Tot F F') : Mat f F' :=
  ⟨fun c => by rw [t]; exact h.o c, fun c => by rw [t]; exact h.r c, by rw [t]; exact h.bw,
    by rw [t]; exact h.bb⟩

/-- One square contributes at most one man. -/
theorem cg_nb (f : Frame) (F : Board) (g : Nat → Bool) (z : List Sq)
    (hz : ∀ s, s ∈ f.nb → s ∉ z → g (ccod (F s) s) = false) (hn : f.nb.Nodup) :
    cg F g f.nb ≤ z.length := by
  simp only [cg, List.countP_eq_length_filter]
  apply List.Nodup.length_le_of_subset (List.Pairwise.filter _ hn)
  intro s hs
  rw [List.mem_filter] at hs
  apply Classical.byContradiction
  intro h
  rw [hz s hs.1 h] at hs; cases hs.2

/-- The normal form. -/
def Norm (f : Frame) (F : Board) : Prop :=
  F f.w1 = some ⟨.white, .rook⟩ ∧ F f.w2 = some ⟨.white, .rook⟩ ∧ F f.wd = some ⟨.white, .bishop⟩ ∧
  F f.b1 = some ⟨.black, .rook⟩ ∧ F f.b2 = some ⟨.black, .rook⟩ ∧ F f.bd = some ⟨.black, .bishop⟩

set_option maxHeartbeats 4000000 in
theorem canon {f : Frame} {t : Tabs} (S : Setting f.G c m) (hP : QC P) (hf : f.Ok t) {i j : Bool}
    {kw kb : Kind} (hkw : kw = .rook ∨ kw = .queen) (hkb : kb = .rook ∨ kb = .queen) {F : Board}
    (h : Adm f.G c m (f.tm i kw j kb) F) (hM : Mat f F) :
    ∃ F1, Cf P F F1 ∧ St f c m (f.tm false .rook false .rook) F1 ∧ Tot F F1 ∧ Norm f F1 := by
  have hck := hf.ck
  have hck' := hck
  simp only [Frame.ck, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hck'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨m1, m2⟩, m3⟩, m4⟩, m5⟩, m6⟩, m7⟩, m8⟩, m9⟩, m10⟩, d1⟩, d2⟩, d3⟩,
    d4⟩, d5⟩, -⟩, -⟩, hnd⟩, -⟩, -⟩, x1⟩, x2⟩, x3⟩, x4⟩, -⟩ := hck'
  have hnd' := hnd
  simp only [Frame.nb, List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true,
    List.nodup_nil, and_true] at hnd'
  obtain ⟨⟨n12, n1d, n1b, n1b2, n1bd⟩, ⟨n2d, n2b, n2b2, n2bd⟩, ⟨ndb, ndb2, ndbd⟩, ⟨nbb2, nbbd⟩, nb2bd⟩ := hnd'
  -- hostile men that never stand next to a king
  have hw : ∀ T F, St f c m T F → ∀ g, (g = gO .white ∨ g = gR .white) → ∀ s, s = f.b1 ∨ s = f.b2 →
      g (ccod (F s) s) = false := by
    intro T F h g hg s hs
    cases e : g (ccod (F s) s) with
    | false => rfl
    | true =>
      exfalso
      have : F s = some ⟨.white, .rook⟩ ∨ F s = some ⟨.white, .queen⟩ := by
        rcases hg with rfl | rfl
        · exact gO_iff e
        · exact .inl (gR_iff e)
      rcases hs with rfl | rfl <;> rcases this with e | e
      · exact mask_ne h.adm.mem m1 e
      · exact mask_ne h.adm.mem m2 e
      · exact mask_ne h.adm.mem m3 e
      · exact mask_ne h.adm.mem m4 e
  have hb : ∀ T F, St f c m T F → ∀ g, (g = gO .black ∨ g = gR .black) → ∀ s, s = f.w1 ∨ s = f.w2 →
      g (ccod (F s) s) = false := by
    intro T F h g hg s hs
    cases e : g (ccod (F s) s) with
    | false => rfl
    | true =>
      exfalso
      have : F s = some ⟨.black, .rook⟩ ∨ F s = some ⟨.black, .queen⟩ := by
        rcases hg with rfl | rfl
        · exact gO_iff e
        · exact .inl (gR_iff e)
      rcases hs with rfl | rfl <;> rcases this with e | e
      · exact mask_ne h.adm.mem m6 e
      · exact mask_ne h.adm.mem m7 e
      · exact mask_ne h.adm.mem m8 e
      · exact mask_ne h.adm.mem m9 e
  -- a man of a sort that is not next to a king
  have get : ∀ T F, St f c m T F → ∀ g : Nat → Bool, g 0 = false → g 6 = false → g 12 = false →
      ∀ z : List Sq, z.length < cg F g allSq →
      (∀ s, s ∈ f.nb → s ∉ z → g (ccod (F s) s) = false) →
      ∃ q, q ∈ reg f.G.ns ∧ g (ccod (F q) q) = true := fun T F h g h0 h6 h12 z hz hs =>
    avail hck h g h0 h6 h12 (Nat.lt_of_le_of_lt (cg_nb f F g z hs hnd) hz)
  have no : ∀ {F : Board} {s : Sq} {g : Nat → Bool} {p : Piece}, F s = some p →
      g (ccod (some p) s) = false → g (ccod (F s) s) = false := fun h h' => by rw [h]; exact h'
  -- empty all squares outside
  have hT := hf.ckT i kw hkw j kb hkb
  simp only [Frame.ckT, Bool.and_eq_true, List.all_eq_true] at hT
  obtain ⟨⟨⟨⟨⟨t1, t2⟩, t3⟩, t4⟩, t5⟩, t6⟩ := hT
  obtain ⟨F0, c0, a0, tt0, e0, -, -⟩ := absorb S hP t1 _ _ F t2 h (by simp)
  have s0 : St f c m _ F0 := ⟨a0, e0⟩
  have M0 := hM.tot tt0
  -- names for the two squares beside each king
  obtain ⟨u, u', v, v', hu, hu', hv, huv⟩ : ∃ u u' v v', (f.tm i kw j kb).a = u ∧
      (if i then f.w1' else f.w2') = v' ∧ (if i then f.w1 else f.w2) = v ∧
      ((u = f.w1 ∧ v = f.w2 ∧ i = false) ∨ (u = f.w2 ∧ v = f.w1 ∧ i = true)) := by
    cases i
    · exact ⟨f.w1, f.w1, f.w2, f.w2', rfl, rfl, rfl, .inl ⟨rfl, rfl, rfl⟩⟩
    · exact ⟨f.w2, f.w1, f.w1, f.w1', rfl, rfl, rfl, .inr ⟨rfl, rfl, rfl⟩⟩
  obtain ⟨x, x', y, y', hx, hx', hy, hxy⟩ : ∃ x x' y y', (f.tm i kw j kb).c = x ∧
      (if j then f.b1' else f.b2') = y' ∧ (if j then f.b1 else f.b2) = y ∧
      ((x = f.b1 ∧ y = f.b2 ∧ j = false) ∨ (x = f.b2 ∧ y = f.b1 ∧ j = true)) := by
    cases j
    · exact ⟨f.b1, f.b1, f.b2, f.b2', rfl, rfl, rfl, .inl ⟨rfl, rfl, rfl⟩⟩
    · exact ⟨f.b2, f.b1, f.b1, f.b1', rfl, rfl, rfl, .inr ⟨rfl, rfl, rfl⟩⟩
  rw [hv] at t3
  rw [hy] at t4
  have mem6 : ∀ s, s ∈ f.nb ↔ s = u ∨ s = v ∨ s = f.wd ∨ s = x ∨ s = y ∨ s = f.bd := by
    intro s
    simp only [Frame.nb, List.mem_cons, List.not_mem_nil, or_false]
    rcases huv with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> rcases hxy with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;>
      constructor <;> (rintro (h | h | h | h | h | h) <;> simp [h])
  have xb : ∀ s, s = x ∨ s = y → s = f.b1 ∨ s = f.b2 := by
    rcases hxy with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> intro s h
    · exact h
    · exact h.symm
  have uw : ∀ s, s = u ∨ s = v → s = f.w1 ∨ s = f.w2 := by
    rcases huv with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> intro s h
    · exact h
    · exact h.symm
  obtain ⟨q1, q2, q3, q4, q5⟩ : u ≠ v ∧ u ≠ f.wd ∧ u ≠ x ∧ u ≠ y ∧ u ≠ f.bd := by
    rcases huv with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> rcases hxy with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;>
      simp_all [Ne.symm]
  obtain ⟨q6, q7, q8, q9⟩ : v ≠ f.wd ∧ v ≠ x ∧ v ≠ y ∧ v ≠ f.bd := by
    rcases huv with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> rcases hxy with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;>
      simp_all [Ne.symm]
  obtain ⟨q10, q11, q12, q13, q14⟩ : f.wd ≠ x ∧ f.wd ≠ y ∧ x ≠ y ∧ x ≠ f.bd ∧ y ≠ f.bd := by
    rcases hxy with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> simp_all [Ne.symm]
  have du : dk u ≠ dk f.wd ∧ dk v ≠ dk f.wd := by
    rcases huv with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> exact ⟨by assumption, by assumption⟩
  have dx : dk x ≠ dk f.bd ∧ dk y ≠ dk f.bd := by
    rcases hxy with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> exact ⟨by assumption, by assumption⟩
  have inb : ∀ s, s = u ∨ s = v ∨ s = f.wd ∨ s = x ∨ s = y ∨ s = f.bd → s ∈ f.nb := fun s h =>
    (mem6 s).mpr h
  -- step 1: a rook or queen beside the white king
  obtain ⟨F1, p1, J1, hJ1, N1⟩ : ∃ F1 : Board, ∃ p1 : Unit, ∃ J1 : Piece,
      (J1 = ⟨.white, .rook⟩ ∨ J1 = ⟨.white, .queen⟩) ∧ Nx P f c m (f.tm i kw j kb) F0 v J1 F1 := by
    by_cases e : gO .white (ccod (F0 v) v) = true
    · rcases gO_iff e with e | e
      · obtain ⟨F1, N⟩ := exch' S hP t1 hck s0 (t3 ⟨.white, .rook⟩ (by simp [pcs])) (.inl e)
        exact ⟨F1, (), _, .inl rfl, N⟩
      · obtain ⟨F1, N⟩ := exch' S hP t1 hck s0 (t3 ⟨.white, .queen⟩ (by simp [pcs])) (.inl e)
        exact ⟨F1, (), _, .inr rfl, N⟩
    · obtain ⟨q, hq, hg⟩ := get _ _ s0 (gO .white) rfl rfl rfl [u, f.wd, f.bd] (M0.o .white) (by
        intro s hs hz
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hz
        rcases (mem6 s).mp hs with h | h | h | h | h | h
        · exact absurd h hz.1
        · rw [h]; simpa using e
        · exact absurd h hz.2.1
        · exact hw _ _ s0 _ (.inl rfl) s (xb s (.inl h))
        · exact hw _ _ s0 _ (.inl rfl) s (xb s (.inr h))
        · exact absurd h hz.2.2)
      rcases gO_iff hg with e | e
      · obtain ⟨F1, N⟩ := exch' S hP t1 hck s0 (t3 ⟨.white, .rook⟩ (by simp [pcs]))
          (.inr ⟨q, hq, e, fun h => by cases h⟩)
        exact ⟨F1, (), _, .inl rfl, N⟩
      · obtain ⟨F1, N⟩ := exch' S hP t1 hck s0 (t3 ⟨.white, .queen⟩ (by simp [pcs]))
          (.inr ⟨q, hq, e, fun h => by cases h⟩)
        exact ⟨F1, (), _, .inr rfl, N⟩
  obtain ⟨cc1, s1, tt1, e1, o1⟩ := N1
  have M1 := M0.tot tt1
  -- step 2: the same beside the black king
  obtain ⟨F2, p2, J2, hJ2, N2⟩ : ∃ F2 : Board, ∃ p1 : Unit, ∃ J1 : Piece,
      (J1 = ⟨.black, .rook⟩ ∨ J1 = ⟨.black, .queen⟩) ∧ Nx P f c m (f.tm i kw j kb) F1 y J1 F2 := by
    by_cases e : gO .black (ccod (F1 y) y) = true
    · rcases gO_iff e with e | e
      · obtain ⟨F1, N⟩ := exch' S hP t1 hck s1 (t4 ⟨.black, .rook⟩ (by simp [pcs])) (.inl e)
        exact ⟨F1, (), _, .inl rfl, N⟩
      · obtain ⟨F1, N⟩ := exch' S hP t1 hck s1 (t4 ⟨.black, .queen⟩ (by simp [pcs])) (.inl e)
        exact ⟨F1, (), _, .inr rfl, N⟩
    · obtain ⟨q, hq, hg⟩ := get _ _ s1 (gO .black) rfl rfl rfl [x, f.wd, f.bd] (M1.o .black) (by
        intro s hs hz
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hz
        rcases (mem6 s).mp hs with h | h | h | h | h | h
        · exact hb _ _ s1 _ (.inl rfl) s (uw s (.inl h))
        · exact hb _ _ s1 _ (.inl rfl) s (uw s (.inr h))
        · exact absurd h hz.2.1
        · exact absurd h hz.1
        · rw [h]; simpa using e
        · exact absurd h hz.2.2)
      rcases gO_iff hg with e | e
      · obtain ⟨F1, N⟩ := exch' S hP t1 hck s1 (t4 ⟨.black, .rook⟩ (by simp [pcs]))
          (.inr ⟨q, hq, e, fun h => by cases h⟩)
        exact ⟨F1, (), _, .inl rfl, N⟩
      · obtain ⟨F1, N⟩ := exch' S hP t1 hck s1 (t4 ⟨.black, .queen⟩ (by simp [pcs]))
          (.inr ⟨q, hq, e, fun h => by cases h⟩)
        exact ⟨F1, (), _, .inr rfl, N⟩
  obtain ⟨cc2, s2, tt2, e2, o2⟩ := N2
  have M2 := M1.tot tt2
  have hF2u : F2 u = some ⟨.white, kw⟩ := by rw [← hu]; exact s2.adm.has.a
  have hF2x : F2 x = some ⟨.black, kb⟩ := by rw [← hx]; exact s2.adm.has.c
  have hF2v : F2 v = some J1 := by rw [o2 v (inb v (by simp)) q8, e1]
  -- men that are no bishops
  have nB : ∀ (c' : Color) (e : Bool) (p : Piece) (s : Sq), isB (some p) = false →
      gB c' e (ccod (some p) s) = false := by
    intro c' e p s hp
    cases h : gB c' e (ccod (some p) s) with
    | false => rfl
    | true => have := (gB_iff h).1; rw [this] at hp; cases hp
  have hkO : ∀ (c' : Color) (k : Kind), k = .rook ∨ k = .queen → isB (some ⟨c', k⟩) = false := by
    rintro c' k (rfl | rfl) <;> rfl
  have hJO : ∀ (c' : Color) (J : Piece), J = ⟨c', .rook⟩ ∨ J = ⟨c', .queen⟩ → isB (some J) = false := by
    rintro c' J (rfl | rfl) <;> rfl
  -- step 3: the bishop on the diagonal square of the white king
  obtain ⟨F3, cc3, s3, tt3, e3, o3⟩ : ∃ F3, Nx P f c m (f.tm i kw j kb) F2 f.wd ⟨.white, .bishop⟩ F3 := by
    by_cases e : F2 f.wd = some ⟨.white, .bishop⟩
    · exact exch' S hP t1 hck s2 t5 (.inl e)
    · obtain ⟨q, hq, hg⟩ := get _ _ s2 (gB .white (dk f.wd)) (by cases dk f.wd <;> rfl)
        (by cases dk f.wd <;> rfl) (by cases dk f.wd <;> rfl) [] M2.bw (by
        intro s hs _
        rcases (mem6 s).mp hs with h | h | h | h | h | h <;> subst h
        · rw [hF2u]; exact nB _ _ _ _ (hkO _ _ hkw)
        · rw [hF2v]; exact nB _ _ _ _ (hJO _ _ hJ1)
        · cases h : gB .white (dk f.wd) (ccod (F2 f.wd) f.wd) with
          | false => rfl
          | true => exact absurd (gB_iff h).1 e
        · rw [hF2x]; exact nB _ _ _ _ (hkO _ _ hkb)
        · rw [e2]; exact nB _ _ _ _ (hJO _ _ hJ2)
        · cases h : gB .white (dk f.wd) (ccod (F2 f.bd) f.bd) with
          | false => rfl
          | true => exact absurd (gB_iff h).1 (mask_ne s2.adm.mem m5))
      exact exch' S hP t1 hck s2 t5 (.inr ⟨q, hq, (gB_iff hg).1, fun _ => (gB_iff hg).2⟩)
  have M3 := M2.tot tt3
  have hF3u : F3 u = some ⟨.white, kw⟩ := by rw [← hu]; exact s3.adm.has.a
  have hF3x : F3 x = some ⟨.black, kb⟩ := by rw [← hx]; exact s3.adm.has.c
  have hF3v : F3 v = some J1 := by rw [o3 v (inb v (by simp)) q6, hF2v]
  have hF3y : F3 y = some J2 := by rw [o3 y (inb y (by simp)) q11.symm, e2]
  -- step 4: the same for Black
  obtain ⟨F4, cc4, s4, tt4, e4, o4⟩ : ∃ F4, Nx P f c m (f.tm i kw j kb) F3 f.bd ⟨.black, .bishop⟩ F4 := by
    by_cases e : F3 f.bd = some ⟨.black, .bishop⟩
    · exact exch' S hP t1 hck s3 t6 (.inl e)
    · obtain ⟨q, hq, hg⟩ := get _ _ s3 (gB .black (dk f.bd)) (by cases dk f.bd <;> rfl)
        (by cases dk f.bd <;> rfl) (by cases dk f.bd <;> rfl) [] M3.bb (by
        intro s hs _
        rcases (mem6 s).mp hs with h | h | h | h | h | h <;> subst h
        · rw [hF3u]; exact nB _ _ _ _ (hkO _ _ hkw)
        · rw [hF3v]; exact nB _ _ _ _ (hJO _ _ hJ1)
        · cases h : gB .black (dk f.bd) (ccod (F3 f.wd) f.wd) with
          | false => rfl
          | true => exact absurd (gB_iff h).1 (mask_ne s3.adm.mem m10)
        · rw [hF3x]; exact nB _ _ _ _ (hkO _ _ hkb)
        · rw [hF3y]; exact nB _ _ _ _ (hJO _ _ hJ2)
        · cases h : gB .black (dk f.bd) (ccod (F3 f.bd) f.bd) with
          | false => rfl
          | true => exact absurd (gB_iff h).1 e)
      exact exch' S hP t1 hck s3 t6 (.inr ⟨q, hq, (gB_iff hg).1, fun _ => (gB_iff hg).2⟩)
  have M4 := M3.tot tt4
  have hF4u : F4 u = some ⟨.white, kw⟩ := by rw [← hu]; exact s4.adm.has.a
  have hF4x : F4 x = some ⟨.black, kb⟩ := by rw [← hx]; exact s4.adm.has.c
  have hF4d : F4 f.wd = some ⟨.white, .bishop⟩ := by rw [o4 _ (inb _ (by simp)) ndbd, e3]
  have hF4y : F4 y = some J2 := by rw [o4 y (inb y (by simp)) q14, hF3y]
  have nR : ∀ (c' : Color) (p : Piece) (s : Sq), p ≠ ⟨c', .rook⟩ → gR c' (ccod (some p) s) = false := by
    intro c' p s hp
    cases h : gR c' (ccod (some p) s) with
    | false => rfl
    | true => have := gR_iff h; exact absurd (Option.some.inj this) hp
  -- step 5: a rook on `v`
  obtain ⟨F5, cc5, s5, tt5, e5, o5⟩ : ∃ F5, Nx P f c m (f.tm i kw j kb) F4 v ⟨.white, .rook⟩ F5 := by
    by_cases e : F4 v = some ⟨.white, .rook⟩
    · exact exch' S hP t1 hck s4 (t3 _ (by simp [pcs])) (.inl e)
    · obtain ⟨q, hq, hg⟩ := get _ _ s4 (gR .white) rfl rfl rfl [u] (M4.r .white) (by
        intro s hs hz
        rcases (mem6 s).mp hs with h | h | h | h | h | h
        · exact absurd (by simp [h]) hz
        · subst h
          cases h : gR .white (ccod (F4 s) s) with
          | false => rfl
          | true => exact absurd (gR_iff h) e
        · rw [h, hF4d]; exact nR _ _ _ (by simp)
        · exact hw _ _ s4 _ (.inr rfl) s (xb s (.inl h))
        · exact hw _ _ s4 _ (.inr rfl) s (xb s (.inr h))
        · rw [h, e4]; exact nR _ _ _ (by simp))
      exact exch' S hP t1 hck s4 (t3 _ (by simp [pcs])) (.inr ⟨q, hq, gR_iff hg, fun h => by cases h⟩)
  have M5 := M4.tot tt5
  have hF5d : F5 f.wd = some ⟨.white, .bishop⟩ := by rw [o5 _ (inb _ (by simp)) q6.symm, hF4d]
  have hF5bd : F5 f.bd = some ⟨.black, .bishop⟩ := by rw [o5 _ (inb _ (by simp)) q9.symm, e4]
  -- step 6: a rook on `y`
  obtain ⟨F6, cc6, s6, tt6, e6, o6⟩ : ∃ F6, Nx P f c m (f.tm i kw j kb) F5 y ⟨.black, .rook⟩ F6 := by
    by_cases e : F5 y = some ⟨.black, .rook⟩
    · exact exch' S hP t1 hck s5 (t4 _ (by simp [pcs])) (.inl e)
    · obtain ⟨q, hq, hg⟩ := get _ _ s5 (gR .black) rfl rfl rfl [x] (M5.r .black) (by
        intro s hs hz
        rcases (mem6 s).mp hs with h | h | h | h | h | h
        · exact hb _ _ s5 _ (.inr rfl) s (uw s (.inl h))
        · exact hb _ _ s5 _ (.inr rfl) s (uw s (.inr h))
        · rw [h, hF5d]; exact nR _ _ _ (by simp)
        · exact absurd (by simp [h]) hz
        · subst h
          cases h : gR .black (ccod (F5 s) s) with
          | false => rfl
          | true => exact absurd (gR_iff h) e
        · rw [h, hF5bd]; exact nR _ _ _ (by simp))
      exact exch' S hP t1 hck s5 (t4 _ (by simp [pcs])) (.inr ⟨q, hq, gR_iff hg, fun h => by cases h⟩)
  have M6 := M5.tot tt6
  have hF6v : F6 v = some ⟨.white, .rook⟩ := by rw [o6 v (inb v (by simp)) q8, e5]
  have hF6d : F6 f.wd = some ⟨.white, .bishop⟩ := by rw [o6 _ (inb _ (by simp)) q11, hF5d]
  have hF6bd : F6 f.bd = some ⟨.black, .bishop⟩ := by rw [o6 _ (inb _ (by simp)) q14.symm, hF5bd]
  -- the other tempo men
  have hx1 : f.w1' ∈ f.G.ex := by simpa using x1
  have hx2 : f.w2' ∈ f.G.ex := by simpa using x2
  have hx3 : f.b1' ∈ f.G.ex := by simpa using x3
  have hx4 : f.b2' ∈ f.G.ex := by simpa using x4
  have hh7 : Has (f.tm (!i) .rook (!j) .rook) F6 := by
    constructor
    · rcases huv with ⟨-, hh, hi⟩ | ⟨-, hh, hi⟩ <;> subst hi
      · show F6 f.w2 = _; rw [← hh]; exact hF6v
      · show F6 f.w1 = _; rw [← hh]; exact hF6v
    · rcases hxy with ⟨-, hh, hi⟩ | ⟨-, hh, hi⟩ <;> subst hi
      · show F6 f.b2 = _; rw [← hh]; exact e6
      · show F6 f.b1 = _; rw [← hh]; exact e6
    · cases i
      · exact s6.ex _ hx2
      · exact s6.ex _ hx1
    · cases j
      · exact s6.ex _ hx4
      · exact s6.ex _ hx3
  have s7 : St f c m (f.tm (!i) .rook (!j) .rook) F6 := ⟨s6.adm.switch hh7, s6.ex⟩
  have hT' := hf.ckT (!i) .rook (.inl rfl) (!j) .rook (.inl rfl)
  simp only [Frame.ckT, Bool.and_eq_true, List.all_eq_true] at hT'
  obtain ⟨⟨⟨⟨⟨t1', -⟩, t3'⟩, t4'⟩, -⟩, -⟩ := hT'
  have hu2 : (if (!i) then f.w1 else f.w2) = u := by
    rcases huv with ⟨hh, -, hi⟩ | ⟨hh, -, hi⟩ <;> subst hi
    · show f.w1 = u; exact hh.symm
    · show f.w2 = u; exact hh.symm
  have hx2' : (if (!j) then f.b1 else f.b2) = x := by
    rcases hxy with ⟨hh, -, hi⟩ | ⟨hh, -, hi⟩ <;> subst hi
    · show f.b1 = x; exact hh.symm
    · show f.b2 = x; exact hh.symm
  rw [hu2] at t3'
  rw [hx2'] at t4'
  -- step 8: a rook on `u`
  obtain ⟨F8, cc8, s8, tt8, e8, o8⟩ :
      ∃ F8, Nx P f c m (f.tm (!i) .rook (!j) .rook) F6 u ⟨.white, .rook⟩ F8 := by
    by_cases e : F6 u = some ⟨.white, .rook⟩
    · exact exch' S hP t1' hck s7 (t3' _ (by simp [pcs])) (.inl e)
    · obtain ⟨q, hq, hg⟩ := get _ _ s7 (gR .white) rfl rfl rfl [v] (M6.r .white) (by
        intro s hs hz
        rcases (mem6 s).mp hs with h | h | h | h | h | h
        · subst h
          cases h : gR .white (ccod (F6 s) s) with
          | false => rfl
          | true => exact absurd (gR_iff h) e
        · exact absurd (by simp [h]) hz
        · rw [h, hF6d]; exact nR _ _ _ (by simp)
        · exact hw _ _ s7 _ (.inr rfl) s (xb s (.inl h))
        · exact hw _ _ s7 _ (.inr rfl) s (xb s (.inr h))
        · rw [h, hF6bd]; exact nR _ _ _ (by simp))
      exact exch' S hP t1' hck s7 (t3' _ (by simp [pcs])) (.inr ⟨q, hq, gR_iff hg, fun h => by cases h⟩)
  have M8 := M6.tot tt8
  have hF8v : F8 v = some ⟨.white, .rook⟩ := by rw [o8 v (inb v (by simp)) q1.symm, hF6v]
  have hF8d : F8 f.wd = some ⟨.white, .bishop⟩ := by rw [o8 _ (inb _ (by simp)) q2.symm, hF6d]
  have hF8bd : F8 f.bd = some ⟨.black, .bishop⟩ := by rw [o8 _ (inb _ (by simp)) q5.symm, hF6bd]
  have hF8y : F8 y = some ⟨.black, .rook⟩ := by rw [o8 y (inb y (by simp)) q4.symm, e6]
  -- step 9: a rook on `x`
  obtain ⟨F9, cc9, s9, tt9, e9, o9⟩ :
      ∃ F9, Nx P f c m (f.tm (!i) .rook (!j) .rook) F8 x ⟨.black, .rook⟩ F9 := by
    by_cases e : F8 x = some ⟨.black, .rook⟩
    · exact exch' S hP t1' hck s8 (t4' _ (by simp [pcs])) (.inl e)
    · obtain ⟨q, hq, hg⟩ := get _ _ s8 (gR .black) rfl rfl rfl [y] (M8.r .black) (by
        intro s hs hz
        rcases (mem6 s).mp hs with h | h | h | h | h | h
        · exact hb _ _ s8 _ (.inr rfl) s (uw s (.inl h))
        · exact hb _ _ s8 _ (.inr rfl) s (uw s (.inr h))
        · rw [h, hF8d]; exact nR _ _ _ (by simp)
        · subst h
          cases h : gR .black (ccod (F8 s) s) with
          | false => rfl
          | true => exact absurd (gR_iff h) e
        · exact absurd (by simp [h]) hz
        · rw [h, hF8bd]; exact nR _ _ _ (by simp))
      exact exch' S hP t1' hck s8 (t4' _ (by simp [pcs])) (.inr ⟨q, hq, gR_iff hg, fun h => by cases h⟩)
  have hN : Norm f F9 := by
    have g1 : F9 u = some ⟨.white, .rook⟩ := by rw [o9 u (inb u (by simp)) q3, e8]
    have g2 : F9 v = some ⟨.white, .rook⟩ := by rw [o9 v (inb v (by simp)) q7, hF8v]
    have g3 : F9 f.wd = some ⟨.white, .bishop⟩ := by rw [o9 _ (inb _ (by simp)) q10, hF8d]
    have g4 : F9 y = some ⟨.black, .rook⟩ := by rw [o9 y (inb y (by simp)) q12.symm, hF8y]
    have g5 : F9 f.bd = some ⟨.black, .bishop⟩ := by rw [o9 _ (inb _ (by simp)) q13.symm, hF8bd]
    rcases huv with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> rcases hxy with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩
    · exact ⟨g1, g2, g3, e9, g4, g5⟩
    · exact ⟨g1, g2, g3, g4, e9, g5⟩
    · exact ⟨g2, g1, g3, e9, g4, g5⟩
    · exact ⟨g2, g1, g3, g4, e9, g5⟩
  refine ⟨F9, c0.trans (cc1.trans (cc2.trans (cc3.trans (cc4.trans (cc5.trans (cc6.trans
    (cc8.trans cc9))))))), ⟨s9.adm.switch ⟨hN.1, hN.2.2.2.1, s9.ex _ hx1, s9.ex _ hx3⟩, s9.ex⟩,
    tt0.trans (tt1.trans (tt2.trans (tt3.trans (tt4.trans (tt5.trans (tt6.trans
    (tt8.trans tt9))))))), hN⟩

/-- **Two members with the same men occur together.** -/
theorem family {f : Frame} {t : Tabs} (S : Setting f.G c m) (hP : QC P) (hf : f.Ok t)
    {i j i' j' : Bool} {kw kb kw' kb' : Kind} (hkw : kw = .rook ∨ kw = .queen)
    (hkb : kb = .rook ∨ kb = .queen) (hkw' : kw' = .rook ∨ kw' = .queen)
    (hkb' : kb' = .rook ∨ kb' = .queen) {F F' : Board} (h : Adm f.G c m (f.tm i kw j kb) F)
    (h' : Adm f.G c m (f.tm i' kw' j' kb') F') (hM : Mat f F) (ht : Tot F F') : Cf P F F' := by
  obtain ⟨F1, c1, s1, t1, n1⟩ := canon S hP hf hkw hkb h hM
  obtain ⟨F2, c2, s2, t2, n2⟩ := canon S hP hf hkw' hkb' h' (hM.tot ht)
  have hT := hf.ckT false .rook (.inl rfl) false .rook (.inl rfl)
  simp only [Frame.ckT, Bool.and_eq_true] at hT
  refine c1.trans ((same_reg S hP hT.1.1.1.1.1 s1.adm s2.adm ?_ fun s hs => ?_).trans c2.symm)
  · intro g; rw [t2, ht, t1]
  · have hck := hf.ck
    simp only [Frame.ck, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hck
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, h1⟩, h2⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, h3⟩ := hck
    have h3 := h3 s (mem_all s)
    simp only [Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq, beq_iff_eq] at h3
    rcases h3 with (((h3 | h3) | h3) | h3) | h3
    · exact absurd h3 hs
    · rw [s1.ex s h3, s2.ex s h3]
    · simp only [Frame.nb, List.mem_cons, List.not_mem_nil, or_false] at h3
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := n1
      obtain ⟨b1, b2, b3, b4, b5, b6⟩ := n2
      rcases h3 with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [a1, b1]
      · rw [a2, b2]
      · rw [a3, b3]
      · rw [a4, b4]
      · rw [a5, b5]
      · rw [a6, b6]
    · have e : ∀ F, Mem f.G.A0 F → F s = some ⟨.white, .king⟩ := fun F h =>
        mask_eq h (by rw [h3, h1]; rfl)
      rw [e _ s1.adm.mem, e _ s2.adm.mem]
    · have e : ∀ F, Mem f.G.A0 F → F s = some ⟨.black, .king⟩ := fun F h =>
        mask_eq h (by rw [h3, h2]; rfl)
      rw [e _ s1.adm.mem, e _ s2.adm.mem]

end Chess.WonRegion
