import ChessSolve.Won.Region.RegBase
import ChessSolve.Won.Region.RegBits

/-!
# A window with few men

Any two men in a 4x4 window with few men can be exchanged by quiet moves inside the window.
The finite part, that all placements of a content are connected, is a hypothesis here.
-/

namespace Chess.WonRegion
open Chess.Low

/-- Cell `i` of the window with the lower left corner `o`. -/
def cell (o i : Nat) : Sq := ⟨(o + i / 4 * 8 + i % 4) % 64, Nat.mod_lt _ (by decide)⟩

def org (o : Nat) : Prop := o % 8 ≤ 4 ∧ o / 8 ≤ 4

theorem org_mem {o : Nat} (h : org o) : o ∈ (List.range 40).filter fun o => o % 8 ≤ 4 := by
  simp only [org] at h
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
  omega

theorem cell_val {o i : Nat} (h : org o) (hi : i < 16) : (cell o i).val = o + i / 4 * 8 + i % 4 := by
  simp only [org] at h
  simp only [cell]; omega

theorem cell_inj {o i j : Nat} (h : org o) (hi : i < 16) (hj : j < 16) (e : cell o i = cell o j) :
    i = j := by
  have := congrArg Fin.val e
  rw [cell_val h hi, cell_val h hj] at this
  omega

/-- Dark squares; a1 is dark. -/
def dk (s : Sq) : Bool := (s.val / 8 + s.val % 8) % 2 == 0

def evn (i : Nat) : Bool := (i / 4 + i % 4) % 2 == 0

theorem dk_cell {o i : Nat} (h : org o) (hi : i < 16) :
    dk (cell o i) = (evn i == dk (cell o 0)) := by
  simp only [dk, evn, cell_val h hi, cell_val h (by decide : 0 < 16), Nat.zero_div, Nat.zero_mul,
    Nat.zero_mod, Nat.add_zero]
  simp only [org] at h
  have h1 : (o + i / 4 * 8 + i % 4) / 8 = o / 8 + i / 4 := by omega
  have h2 : (o + i / 4 * 8 + i % 4) % 8 = o % 8 + i % 4 := by omega
  rw [h1, h2]
  generalize o / 8 = p
  generalize o % 8 = q
  generalize i / 4 = r
  generalize i % 4 = s
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq]
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq]
  omega

/-- The type of a man: rooks and queens 0, knights 1, bishops 2 or 3 by the colour of the cell. -/
def tyk (k : Kind) (e : Bool) : Nat :=
  match k with
  | .rook | .queen => 0
  | .knight => 1
  | .bishop => if e then 2 else 3
  | _ => 4

def okK (k : Kind) : Bool := match k with | .rook | .queen | .knight | .bishop => true | _ => false

theorem tyk_lt {k : Kind} (h : okK k = true) (e : Bool) : tyk k e < 4 := by
  cases k <;> simp only [okK, Bool.false_eq_true] at h <;> cases e <;> decide

/-- The direction of a step. -/
def drc (q : Nat × Nat × Bool) : Int × Int :=
  let d : Int × Int := match q.2.1 with
    | 1 => (1, 0) | 4 => (0, 1) | 5 => (1, 1) | 3 => (-1, 1)
    | 9 => (1, 2) | 7 => (-1, 2) | 6 => (2, 1) | _ => (-2, 1)
  if q.2.2 then d else (-d.1, -d.2)

theorem adj_slide {ds : List (Int × Int)} {d : Int × Int} (hd : d ∈ ds) {x y : Sq}
    (h : shift x d = some y) : slideOk full ds x y = true := by
  simp only [slideOk, List.any_eq_true]
  have e : ray x d = y :: ([2, 3, 4, 5, 6, 7].filterMap fun k : Int =>
      shift x (k * d.1, k * d.2)) := by
    simp only [ray]
    rw [List.filterMap_cons]
    simp only [Int.one_mul, h]
  refine ⟨d, hd, ?_⟩
  rw [e]
  simp

def drs : Nat → List (Int × Int)
  | 0 => rookDirs
  | 1 => knightDirs
  | _ => bishopDirs

theorem stp_shift : ∀ o ∈ (List.range 40).filter (fun o => o % 8 ≤ 4), ∀ t ∈ [0, 1, 2],
    ((mvs t).all fun q => (List.range 16).all fun a => !q.1.testBit a ||
      (let a' := if q.2.2 then a + q.2.1 else a - q.2.1
       shift (cell o a) (drc q) == some (cell o a') &&
       shift (cell o a') (-(drc q).1, -(drc q).2) == some (cell o a))) = true := by
  decide +kernel

theorem stp_geo {o : Nat} (ho : org o) {k : Kind} (hk : okK k = true) (c : Color) (e : Bool)
    {a a' : Nat} (ha : a < 16) (h : stp (tyk k e) a a' = true) :
    geo full c k (cell o a) (cell o a') none = true ∧
    geo full c k (cell o a') (cell o a) none = true := by
  simp only [stp, List.any_eq_true, Bool.and_eq_true] at h
  obtain ⟨q, hq, h1, h2⟩ := h
  have hq' : q ∈ mvs (tyk k true) := by
    cases k <;> simp only [okK, Bool.false_eq_true] at hk <;> cases e <;> exact hq
  have h3 := stp_shift o (org_mem ho) (tyk k true) (by cases k <;> simp_all [okK, tyk])
  rw [List.all_eq_true] at h3
  replace h3 := h3 q hq'
  rw [List.all_eq_true] at h3
  replace h3 := h3 a (List.mem_range.mpr ha)
  have h4 : (if q.2.2 then a + q.2.1 else a - q.2.1) = a' := by
    cases hu : q.2.2 <;> simp only [hu, ite_true, ite_false, Bool.false_eq_true, beq_iff_eq] at h2 ⊢ <;>
      omega
  simp only [h1, h4, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at h3
  have dr : ∀ t ∈ [0, 1, 2], ∀ q ∈ mvs t, drc q ∈ drs t ∧ (-(drc q).1, -(drc q).2) ∈ drs t := by
    decide
  have kd : ∀ d, d ∈ rookDirs → d ∈ kingDirs := by decide
  cases k with
  | pawn => cases hk
  | king => cases hk
  | knight =>
    have := dr 1 (by simp) q hq'
    simp only [geo, Bool.and_eq_true, List.any_eq_true, beq_iff_eq]
    exact ⟨⟨trivial, _, this.1, h3.1⟩, ⟨trivial, _, this.2, h3.2⟩⟩
  | rook =>
    have := dr 0 (by simp) q hq'
    simp only [geo, Bool.and_eq_true, beq_iff_eq]
    exact ⟨⟨trivial, adj_slide this.1 h3.1⟩, ⟨trivial, adj_slide this.2 h3.2⟩⟩
  | queen =>
    have := dr 0 (by simp) q hq'
    simp only [geo, Bool.and_eq_true, beq_iff_eq]
    exact ⟨⟨trivial, adj_slide (kd _ this.1) h3.1⟩, ⟨trivial, adj_slide (kd _ this.2) h3.2⟩⟩
  | bishop =>
    have := dr 2 (by simp) q hq'
    simp only [geo, Bool.and_eq_true, beq_iff_eq]
    exact ⟨⟨trivial, adj_slide this.1 h3.1⟩, ⟨trivial, adj_slide this.2 h3.2⟩⟩

/-! ## Boards with labelled men in a window -/

/-- The men `ms` stand on the cells `p`, everything else as in `z`. -/
def brd (z : Board) (o : Nat) (ms : List Piece) (p : Nat → Nat) : Board := fun s =>
  match (List.range ms.length).find? (fun i => cell o (p i) == s) with
  | some i => ms[i]?
  | none => z s

/-- The cells are different cells of the window. -/
def Dif (n : Nat) (p : Nat → Nat) : Prop :=
  ∀ i, i < n → p i < 16 ∧ ∀ j, j < i → p j ≠ p i

theorem Dif.inj {n : Nat} {p : Nat → Nat} (h : Dif n p) {i j : Nat} (hi : i < n) (hj : j < n)
    (e : p i = p j) : i = j := by
  rcases Nat.lt_trichotomy i j with h1 | h1 | h1
  · exact absurd e ((h j hj).2 i h1)
  · exact h1
  · exact absurd e.symm ((h i hi).2 j h1)

theorem brd_at {z : Board} {o : Nat} (ho : org o) {ms : List Piece} {p : Nat → Nat}
    (hp : Dif ms.length p) {i : Nat} (hi : i < ms.length) : brd z o ms p (cell o (p i)) = ms[i]? := by
  simp only [brd]
  cases h : (List.range ms.length).find? (fun j => cell o (p j) == cell o (p i)) with
  | none =>
    have := List.find?_eq_none.mp h i (List.mem_range.mpr hi)
    simp at this
  | some j =>
    have h1 := List.find?_some h
    have h2 := List.mem_range.mp (List.mem_of_find?_eq_some h)
    simp only [beq_iff_eq] at h1
    rw [hp.inj h2 hi (cell_inj ho (hp j h2).1 (hp i hi).1 h1)]

theorem brd_off {z : Board} {o : Nat} {ms : List Piece} {p : Nat → Nat} {s : Sq}
    (h : ∀ i, i < ms.length → cell o (p i) ≠ s) : brd z o ms p s = z s := by
  simp only [brd]
  rw [List.find?_eq_none.mpr]
  intro i hi
  simpa using h i (List.mem_range.mp hi)

theorem brd_ext {z : Board} {o : Nat} {ms : List Piece} {p q : Nat → Nat}
    (h : ∀ i, i < ms.length → p i = q i) : brd z o ms p = brd z o ms q := by
  funext s
  simp only [brd]
  have : (List.range ms.length).find? (fun i => cell o (p i) == s) =
      (List.range ms.length).find? (fun i => cell o (q i) == s) := by
    have : ∀ l : List Nat, (∀ i ∈ l, i < ms.length) →
        l.find? (fun i => cell o (p i) == s) = l.find? (fun i => cell o (q i) == s) := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons a l ih =>
        intro hl
        simp only [List.find?_cons, h a (hl a (by simp)), ih fun i hi => hl i (by simp [hi])]
    exact this _ fun i hi => List.mem_range.mp hi
  rw [this]

/-- A step in the window is a move on the board. -/
theorem brd_upd {z : Board} {o : Nat} (ho : org o) {ms : List Piece} {p : Nat → Nat}
    (hp : Dif ms.length p) {i a : Nat} (hi : i < ms.length) (hq : Dif ms.length (upd p i a))
    (hz : ∀ j, j < 16 → z (cell o j) = none) :
    brd z o ms (upd p i a) = mv (brd z o ms p) (cell o (p i)) (cell o a) ms[i] := by
  have ha : a < 16 := by simpa [upd] using (hq i hi).1
  have hne : ∀ j, j < ms.length → j ≠ i → p j ≠ a := by
    intro j hj hji e
    apply hji
    apply hq.inj hj hi
    simp [upd, hji, e]
  funext s
  simp only [mv, setSq]
  by_cases h1 : s = cell o a
  · subst h1
    have := brd_at (z := z) ho hq hi
    simp only [upd, ite_true] at this
    rw [ite_eq_left rfl]
    simpa [upd, hi] using this
  · rw [ite_eq_right h1]
    by_cases h2 : s = cell o (p i)
    · subst h2
      rw [ite_eq_left rfl, brd_off, hz _ (hp i hi).1]
      intro j hj e
      by_cases hji : j = i
      · subst hji; simp only [upd, ite_true] at e; exact h1 e.symm
      · simp only [upd, hji, ite_false] at e
        exact hji (hp.inj hj hi (cell_inj ho (hp j hj).1 (hp i hi).1 e))
    · rw [ite_eq_right h2]
      by_cases h3 : ∃ j, j < ms.length ∧ cell o (p j) = s
      · obtain ⟨j, hj, rfl⟩ := h3
        have hji : j ≠ i := by rintro rfl; exact h2 rfl
        have := brd_at (z := z) ho hq hj
        simp only [upd, hji, ite_false] at this
        rw [this, brd_at ho hp hj]
      · have h3 : ∀ j, j < ms.length → cell o (p j) ≠ s := fun j hj e => h3 ⟨j, hj, e⟩
        rw [brd_off h3, brd_off]
        intro j hj e
        by_cases hji : j = i
        · subst hji; simp only [upd, ite_true] at e; exact h1 e.symm
        · simp only [upd, hji, ite_false] at e; exact h3 j hj e

/-- All placements of men of the types `ts` in a window are connected. -/
def Cont (ts : List Nat) : Prop :=
  ∃ p0, Sat (masks ts 0xffff) p0 ∧ ∀ I : (Nat → Nat) → Prop,
    (∀ p q, (∀ i, i < ts.length → p i = q i) → I p → I q) →
    (∀ p i a, i < ts.length → Sat (masks ts 0xffff) p → Sat (masks ts 0xffff) (upd p i a) →
      stp (ts.getD i 0) (p i) a = true → I p → I (upd p i a)) →
    I p0 → ∀ p, Sat (masks ts 0xffff) p → I p

/-- The contents of a square in a region: empty, or any man but a pawn or a king. -/
def FULL : Nat := 0xf3d

theorem full_ok {c : Color} {k : Kind} : FULL.testBit (cod (some ⟨c, k⟩)) = okK k := by
  cases c <;> cases k <;> decide

theorem dom_lt (t : Nat) : dom t < 2 ^ 16 := by
  unfold dom; split <;> decide

theorem bit_lt {m i : Nat} (hm : m < 2 ^ 16) (h : m.testBit i = true) : i < 16 := by
  by_cases h2 : i < 16
  · exact h2
  · have h3 : 2 ^ 16 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (by omega)] at h; cases h

theorem masks_get {ts : List Nat} {av i : Nat} (hi : i < ts.length) :
    (masks ts av).getD i 0 = dom (ts.getD i 0) &&& av := by
  simp [masks, List.getD_eq_getElem?_getD, hi]

theorem Sat.dif {ts : List Nat} {p : Nat → Nat} (h : Sat (masks ts 0xffff) p) :
    Dif ts.length p := by
  intro i hi
  have hi' : i < (masks ts 0xffff).length := by simpa [masks] using hi
  refine ⟨?_, (h i hi').2⟩
  have := (h i hi').1
  rw [masks_get hi, Nat.testBit_and, Bool.and_eq_true] at this
  exact bit_lt (dom_lt _) this.1

/-- Boards with the same labelled men in the window are connected. -/
theorem brd_conn {P : Position → Prop} (hP : QC P) {T : Tm} (hT : T.ok = true) {A : Abs}
    (hA : safeT T A = true) {z : Board} {o : Nat} (ho : org o) {ms : List Piece} {ts : List Nat}
    (hl : ts.length = ms.length) (hW : ∀ i, i < 16 → A (cell o i) = FULL)
    (hz : ∀ j, j < 16 → z (cell o j) = none) (hzA : Mem A z)
    (hms : ∀ i (h : i < ms.length), okK ms[i].kind = true ∧ ∃ e, ts.getD i 0 = tyk ms[i].kind e)
    (hc : Cont ts) {p q : Nat → Nat} (hp : Sat (masks ts 0xffff) p) (hq : Sat (masks ts 0xffff) q) :
    Cn P T (brd z o ms p) (brd z o ms q) := by
  have hM : ∀ p, Sat (masks ts 0xffff) p → Mem A (brd z o ms p) := by
    intro p hp s
    have hd := hp.dif
    rw [hl] at hd
    by_cases h3 : ∃ j, j < ms.length ∧ cell o (p j) = s
    · obtain ⟨j, hj, rfl⟩ := h3
      rw [brd_at ho hd hj, hW _ (hd j hj).1, List.getElem?_eq_getElem hj, full_ok]
      exact (hms j hj).1
    · rw [brd_off fun j hj e => h3 ⟨j, hj, e⟩]; exact hzA s
  have hF : ∀ i, i < 16 → T.sq (cell o i) = false := by
    intro i hi
    simp only [safeT, Bool.and_eq_true, beq_iff_eq] at hA
    have h1 := hW i hi
    cases e : T.sq (cell o i) with
    | false => rfl
    | true =>
      simp only [Tm.sq, Bool.or_eq_true, beq_iff_eq] at e
      exfalso
      rcases e with ((e | e) | e) | e <;> rw [e] at h1
      · rw [hA.1.1.1.1] at h1; cases h1
      · rw [hA.1.1.1.2] at h1; cases h1
      · rw [hA.1.1.2] at h1; cases h1
      · rw [hA.1.2] at h1; cases h1
  obtain ⟨p0, hp0, hc⟩ := hc
  have key : ∀ p, Sat (masks ts 0xffff) p → Cn P T (brd z o ms p0) (brd z o ms p) := by
    refine hc (fun p => Cn P T (brd z o ms p0) (brd z o ms p)) ?_ ?_ Cn.rfl
    · intro p q h h'
      rw [← brd_ext (p := p) (q := q) (by rwa [← hl])]; exact h'
    · intro p i a hi hp hq hs h
      have dp := hp.dif
      have dq := hq.dif
      rw [hl] at dp dq hi
      have e := brd_upd (z := z) ho dp hi dq hz
      have ha : a < 16 := by simpa [upd] using (dq i hi).1
      have hx := brd_at (z := z) ho dp hi
      rw [List.getElem?_eq_getElem hi] at hx
      have hy : brd z o ms p (cell o a) = none := by
        rw [brd_off, hz a ha]
        intro j hj e
        have h4 := cell_inj ho (dp j hj).1 ha e
        by_cases hji : j = i
        · subst hji
          -- a step does not stay on its cell
          rw [h4] at hs
          simp only [stp, List.any_eq_true, Bool.and_eq_true] at hs
          obtain ⟨r, hr, -, hs⟩ := hs
          have hr0 : r.2.1 ≠ 0 := by
            have : ∀ t, t < 3 → ∀ q ∈ mvs t, q.2.1 ≠ 0 := by decide
            generalize ts.getD j 0 = t at hr
            match t with
            | 0 => exact this 0 (by decide) r hr
            | 1 => exact this 1 (by decide) r hr
            | n + 2 => exact this 2 (by decide) r hr
          split at hs <;> simp only [beq_iff_eq] at hs <;> omega
        · exact hji (dq.inj hj hi (by simp [upd, hji, h4]))
      obtain ⟨h5, u, h6⟩ := hms i hi
      rw [h6] at hs
      have hg := stp_geo ho h5 ms[i].color u (dp i hi).1 hs
      refine h.trans ?_
      rw [e]
      exact Cn.move (f := full) hP hT (safeT_free hA (hM p hp)) (safeT_ks hA (hM p hp))
        (by rw [← e]; exact safeT_ks hA (hM _ hq)) hx hy (hF a ha)
        (fun s h => by simp [full] at h) hg.1 hg.2
  exact (key p hp).symm.trans (key q hq)

/-! ## Counting men -/

def men (b : Board) (l : List Sq) : Nat := l.countP fun s => (b s).isSome

def isB : Option Piece → Bool
  | some ⟨_, .bishop⟩ => true
  | _ => false

/-- Bishops on the squares of `l` of one colour. -/
def bis (b : Board) (e : Bool) (l : List Sq) : Nat := l.countP fun s => isB (b s) && dk s == e

def cells (o : Nat) : List Sq := (List.range 16).map (cell o)

theorem mem_cells {o : Nat} {s : Sq} : s ∈ cells o ↔ ∃ i, i < 16 ∧ cell o i = s := by
  simp [cells]

/-- The contents of `x` and `y` are exchanged. -/
def sw (b : Board) (x y : Sq) : Board := fun s => if s = x then b y else if s = y then b x else b s

/-- After the exchange no bishop has changed the colour of its square. -/
def swOK (b : Board) (x y : Sq) : Prop := dk x = dk y ∨ (isB (b x) = false ∧ isB (b y) = false)

/-- All contents with at most `c` men and at most `m` bishops of each colour are connected. -/
def HW (c m : Nat) : Prop := ∀ n0 n1 n2 n3, n0 + n1 + n2 + n3 ≤ c → n2 ≤ m → n3 ≤ m →
  Cont (List.replicate n0 0 ++ List.replicate n1 1 ++ List.replicate n2 2 ++ List.replicate n3 3)

/-- The type of the man on a cell, or 9. -/
def typ (b : Board) (o i : Nat) : Nat :=
  match b (cell o i) with
  | some p => if okK p.kind then tyk p.kind (evn i) else 9
  | none => 9

def grp (b : Board) (o t : Nat) : List Nat := (List.range 16).filter fun i => typ b o i == t

def lst (b : Board) (o : Nat) : List Nat := grp b o 0 ++ grp b o 1 ++ grp b o 2 ++ grp b o 3

theorem mem_grp {b : Board} {o t i : Nat} : i ∈ grp b o t ↔ i < 16 ∧ typ b o i = t := by
  simp [grp]

theorem mem_lst {b : Board} {o i : Nat} : i ∈ lst b o ↔ i < 16 ∧ typ b o i < 4 := by
  simp only [lst, List.mem_append, mem_grp]; omega

theorem nodup_lst (b : Board) (o : Nat) : (lst b o).Nodup := by
  have h : ∀ t, (grp b o t).Nodup := fun t => List.Pairwise.filter _ List.nodup_range
  simp only [lst, List.nodup_append, List.mem_append, mem_grp]
  refine ⟨⟨⟨h 0, h 1, ?_⟩, h 2, ?_⟩, h 3, ?_⟩ <;> intro a ha a' ha' e <;> subst e <;> omega

theorem grp_typ (b : Board) (o t : Nat) :
    (grp b o t).map (typ b o) = List.replicate (grp b o t).length t := by
  rw [List.eq_replicate_iff]
  refine ⟨by simp, fun x hx => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  exact (mem_grp.mp hi).2

theorem lst_typ (b : Board) (o : Nat) : (lst b o).map (typ b o) =
    List.replicate (grp b o 0).length 0 ++ List.replicate (grp b o 1).length 1 ++
    List.replicate (grp b o 2).length 2 ++ List.replicate (grp b o 3).length 3 := by
  simp only [lst, List.map_append, grp_typ]

theorem countP_le_of {α : Type} {l : List α} {p q : α → Bool} (h : ∀ x ∈ l, p x = true → q x = true) :
    l.countP p ≤ l.countP q := List.countP_mono_left h

theorem lst_len (b : Board) (o : Nat) : (lst b o).length ≤ men b (cells o) := by
  have h1 : (lst b o).length = ((List.range 16).filter fun i => decide (typ b o i < 4)).length := by
    apply List.Perm.length_eq
    rw [List.perm_ext_iff_of_nodup (nodup_lst b o) (List.Pairwise.filter _ List.nodup_range)]
    intro i
    simp [mem_lst]
  rw [h1, men, cells, List.countP_map, ← List.countP_eq_length_filter]
  apply countP_le_of
  intro i _ h
  simp only [Function.comp, decide_eq_true_eq] at h ⊢
  cases hb : b (cell o i) with
  | none => simp [typ, hb] at h
  | some p => rfl

theorem grp_bis {b : Board} {o : Nat} (ho : org o) (e : Bool) :
    (grp b o (if e then 2 else 3)).length ≤ bis b (e == dk (cell o 0)) (cells o) := by
  rw [grp, bis, cells, List.countP_map, ← List.countP_eq_length_filter]
  apply countP_le_of
  intro i hi h
  have hi := List.mem_range.mp hi
  simp only [Function.comp, typ, beq_iff_eq] at h ⊢
  rw [dk_cell ho hi]
  cases hb : b (cell o i) with
  | none => rw [hb] at h; cases e <;> simp at h
  | some p =>
    obtain ⟨c, k⟩ := p
    rw [hb] at h
    cases k <;> cases e <;> cases he : evn i <;> simp [okK, tyk, he] at h <;> simp [isB]

theorem nodup_inj {α : Type} {l : List α} (h : l.Nodup) {i j : Nat} (hi : i < l.length)
    (hj : j < l.length) (e : l[i] = l[j]) : i = j := by
  rw [List.Nodup, List.pairwise_iff_getElem] at h
  rcases Nat.lt_trichotomy i j with h1 | h1 | h1
  · exact absurd e (h i j hi hj h1)
  · exact h1
  · exact absurd e.symm (h j i hj hi h1)

theorem getD_eq {α : Type} {l : List α} {i : Nat} (h : i < l.length) (d : α) : l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, h]

/-- Exchange of two squares of a window with few men. -/
theorem win_sw {P : Position → Prop} (hP : QC P) {T : Tm} (hT : T.ok = true) {A : Abs}
    (hA : safeT T A = true) {c m : Nat} (hc : HW c m) {o : Nat} (ho : org o)
    (hW : ∀ i, i < 16 → A (cell o i) = FULL) {b : Board} (hb : Mem A b)
    (h1 : men b (cells o) ≤ c) (h2 : ∀ e, bis b e (cells o) ≤ m) {x y : Sq} (hx : x ∈ cells o)
    (hy : y ∈ cells o) (hs : swOK b x y) : Cn P T b (sw b x y) := by
  obtain ⟨u, hu, rfl⟩ := mem_cells.mp hx
  obtain ⟨v, hv, rfl⟩ := mem_cells.mp hy
  -- the men and their cells
  let L := lst b o
  let ms : List Piece := L.map fun i => (b (cell o i)).getD ⟨.white, .rook⟩
  let ts : List Nat := L.map (typ b o)
  let p : Nat → Nat := fun i => L.getD i 0
  let σ : Nat → Nat := fun i => if i = u then v else if i = v then u else i
  let z : Board := fun s => if s ∈ cells o then none else b s
  have hlm : ms.length = L.length := by simp [ms]
  have hlt : ts.length = L.length := by simp [ts]
  have hb' : ∀ i, i < 16 → ∀ q, b (cell o i) = some q → okK q.kind = true := by
    intro i hi q hq
    have := hb (cell o i)
    rw [hW i hi, hq, full_ok] at this
    exact this
  have hL : ∀ i, i ∈ L ↔ i < 16 ∧ (b (cell o i)).isSome = true := by
    intro i
    rw [mem_lst]
    constructor
    · rintro ⟨h, h'⟩
      refine ⟨h, ?_⟩
      cases hq : b (cell o i) with
      | none => simp [typ, hq] at h'
      | some q => rfl
    · rintro ⟨h, h'⟩
      refine ⟨h, ?_⟩
      cases hq : b (cell o i) with
      | none => simp [hq] at h'
      | some q => simp [typ, hq, hb' i h q hq, tyk_lt]
  have hpL : ∀ i, i < L.length → p i ∈ L := by
    intro i hi; simp only [p, getD_eq hi]; exact List.getElem_mem hi
  have hLp : ∀ i, i ∈ L → ∃ j, j < L.length ∧ p j = i := by
    intro i hi
    obtain ⟨j, hj, e⟩ := List.getElem_of_mem hi
    exact ⟨j, hj, by simp only [p, getD_eq hj, e]⟩
  have hinj : ∀ i j, i < L.length → j < i → p j ≠ p i := by
    intro i j hi hj e
    have hj' : j < L.length := by omega
    simp only [p, getD_eq hi, getD_eq hj'] at e
    have := nodup_inj (nodup_lst b o) _ _ e
    omega
  have hσ16 : ∀ i, i < 16 → σ i < 16 := by
    intro i hi; simp only [σ]; split <;> (try split) <;> omega
  have hσσ : ∀ i, σ (σ i) = i := by
    intro i; simp only [σ]
    by_cases h3 : i = u
    · subst h3
      by_cases h4 : v = i
      · subst h4; simp
      · simp [h4]
    · by_cases h4 : i = v
      · subst h4; simp [h3]
      · simp [h3, h4]
  have hσi : ∀ i j, σ i = σ j → i = j := by
    intro i j h; rw [← hσσ i, h, hσσ]
  have hmsi : ∀ i (hi : i < L.length), b (cell o (p i)) = some (ms[i]'(by rw [hlm]; exact hi)) := by
    intro i hi
    have := ((hL _).mp (hpL i hi)).2
    simp only [ms, List.getElem_map]
    simp only [p, getD_eq hi] at this ⊢
    cases hq : b (cell o L[i]) with
    | none => simp [hq] at this
    | some q => rfl
  have htsi : ∀ i, i < L.length → ts.getD i 0 = typ b o (p i) := by
    intro i hi
    rw [getD_eq (by rw [hlt]; exact hi)]
    simp only [ts, List.getElem_map, p, getD_eq hi]
  have hty : ∀ i (hi : i < L.length), ts.getD i 0 =
      tyk (ms[i]'(by rw [hlm]; exact hi)).kind (evn (p i)) := by
    intro i hi
    rw [htsi i hi, typ, hmsi i hi]
    simp only
    rw [ite_eq_left (hb' _ ((hL _).mp (hpL i hi)).1 _ (hmsi i hi))]
  have hdom : ∀ i, i < 16 → ∀ k e, (dom (tyk k e)).testBit i =
      match k with | .bishop => evn i == e | _ => true := by
    have : ∀ i, i < 16 → ∀ k ∈ [Kind.pawn, .knight, .bishop, .rook, .queen, .king],
        ∀ e ∈ [true, false], (dom (tyk k e)).testBit i =
          match k with | .bishop => evn i == e | _ => true := by decide
    intro i hi k e
    exact this i hi k (by cases k <;> simp) e (by cases e <;> simp)
  have hsat : ∀ q : Nat → Nat, (∀ i, i < 16 → q i < 16) → (∀ i j, q i = q j → i = j) →
      (∀ i (hi : i < L.length), (ms[i]'(by rw [hlm]; exact hi)).kind = .bishop →
        evn (q (p i)) = evn (p i)) → Sat (masks ts 0xffff) (fun i => q (p i)) := by
    intro q h16 hi hq i hi'
    have hi' : i < L.length := by simpa [masks, hlt] using hi'
    have hp16 := ((hL _).mp (hpL i hi')).1
    refine ⟨?_, fun j hj e => hinj i j hi' hj (hi _ _ e)⟩
    rw [masks_get (by rw [hlt]; exact hi'), Nat.testBit_and, hty i hi', hdom _ (h16 _ hp16),
      Bool.and_eq_true]
    constructor
    · have := hq i hi'
      cases hk : (ms[i]'(by rw [hlm]; exact hi')).kind <;> simp only
      rw [this hk]; simp
    · rw [show 0xffff = 2 ^ 16 - 1 from rfl, Nat.testBit_two_pow_sub_one]
      simpa using h16 _ hp16
  have s1 : Sat (masks ts 0xffff) p := hsat (fun i => i) (fun _ h => h) (fun _ _ h => h) (fun _ _ _ => rfl)
  have s2 : Sat (masks ts 0xffff) (fun i => σ (p i)) := by
    refine hsat σ hσ16 hσi fun i hi hk => ?_
    have hbi := hmsi i hi
    rcases hs with hs | ⟨hs1, hs2⟩
    · rw [dk_cell ho hu, dk_cell ho hv] at hs
      have : evn u = evn v := by
        revert hs; cases evn u <;> cases evn v <;> cases dk (cell o 0) <;> simp
      simp only [σ]; split
      · rename_i h; rw [h, this]
      · split
        · rename_i h; rw [h, this]
        · rfl
    · have hB : isB (b (cell o (p i))) = true := by
        rw [hbi]; revert hk; generalize (ms[i]'(by rw [hlm]; exact hi)) = r
        obtain ⟨c, k⟩ := r; rintro rfl; rfl
      simp only [σ]; split
      · rename_i h; rw [h, hs1] at hB; cases hB
      · split
        · rename_i h; rw [h, hs2] at hB; cases hB
        · rfl
  have e1 : brd z o ms p = b := by
    funext s
    by_cases h3 : ∃ j, j < ms.length ∧ cell o (p j) = s
    · obtain ⟨j, hj, rfl⟩ := h3
      have hd := s1.dif
      rw [hlt, ← hlm] at hd
      rw [brd_at ho hd hj, hmsi j (by rw [← hlm]; exact hj), List.getElem?_eq_getElem hj]
    · rw [brd_off fun j hj e => h3 ⟨j, hj, e⟩]
      simp only [z]; split
      · rename_i hs'
        obtain ⟨i, hi, rfl⟩ := mem_cells.mp hs'
        cases hq : b (cell o i) with
        | none => rfl
        | some q =>
          exfalso
          obtain ⟨j, hj, e⟩ := hLp i ((hL i).mpr ⟨hi, by simp [hq]⟩)
          exact h3 ⟨j, by rw [hlm]; exact hj, by rw [e]⟩
      · rfl
  have hswc : ∀ i, i < 16 → sw b (cell o u) (cell o v) (cell o (σ i)) = b (cell o i) := by
    intro i hi
    have hne : ∀ a b, a < 16 → b < 16 → (cell o a = cell o b ↔ a = b) := fun a b ha hb =>
      ⟨cell_inj ho ha hb, fun h => by rw [h]⟩
    simp only [sw, hne _ _ (hσ16 i hi) hu, hne _ _ (hσ16 i hi) hv]
    simp only [σ]
    by_cases h3 : i = u
    · subst h3
      by_cases h4 : v = i
      · subst h4; simp
      · simp [h4]
    · by_cases h4 : i = v
      · subst h4; simp [h3]
      · simp [h3, h4]
  have e2 : brd z o ms (fun i => σ (p i)) = sw b (cell o u) (cell o v) := by
    funext s
    by_cases h3 : ∃ j, j < ms.length ∧ cell o (σ (p j)) = s
    · obtain ⟨j, hj, rfl⟩ := h3
      have hd := s2.dif
      rw [hlt, ← hlm] at hd
      have := brd_at (z := z) ho hd hj
      have hj' : j < L.length := by rw [← hlm]; exact hj
      rw [this, hswc _ ((hL _).mp (hpL j hj')).1, hmsi j hj', List.getElem?_eq_getElem hj]
    · rw [brd_off fun j hj e => h3 ⟨j, hj, e⟩]
      simp only [z]; split
      · rename_i hs'
        obtain ⟨i, hi, rfl⟩ := mem_cells.mp hs'
        have h5 := hswc (σ i) (hσ16 i hi)
        rw [hσσ] at h5
        rw [h5]
        cases hq : b (cell o (σ i)) with
        | none => rfl
        | some q =>
          exfalso
          obtain ⟨j, hj, e⟩ := hLp (σ i) ((hL _).mpr ⟨hσ16 i hi, by simp [hq]⟩)
          exact h3 ⟨j, by rw [hlm]; exact hj, by rw [e, hσσ]⟩
      · rename_i hs'
        have h6 : s ≠ cell o u := by rintro rfl; exact hs' (mem_cells.mpr ⟨u, hu, rfl⟩)
        have h7 : s ≠ cell o v := by rintro rfl; exact hs' (mem_cells.mpr ⟨v, hv, rfl⟩)
        simp [sw, h6, h7]
  have hC : Cont ts := by
    show Cont ((lst b o).map (typ b o))
    rw [lst_typ]
    apply hc
    · have := lst_len b o
      simp only [lst, List.length_append] at this
      omega
    · exact Nat.le_trans (grp_bis (b := b) ho true) (h2 _)
    · exact Nat.le_trans (grp_bis (b := b) ho false) (h2 _)
  have hzA : Mem A z := by
    intro s
    simp only [z]; split
    · rename_i hs'
      obtain ⟨i, hi, rfl⟩ := mem_cells.mp hs'
      rw [hW i hi]; decide
    · exact hb s
  have := brd_conn hP hT hA (z := z) (ms := ms) (ts := ts) ho (by rw [hlt, hlm]) hW
    (fun j hj => by simp only [z]; rw [ite_eq_left (mem_cells.mpr ⟨j, hj, rfl⟩)]) hzA
    (fun i hi => by
      have hi' : i < L.length := by rw [← hlm]; exact hi
      exact ⟨hb' _ ((hL _).mp (hpL i hi')).1 _ (hmsi i hi'), _, hty i hi'⟩) hC s1 s2
  rwa [e1, e2] at this

end Chess.WonRegion
