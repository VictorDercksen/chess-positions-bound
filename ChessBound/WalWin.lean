import ChessBound.RegCont

/-!
# A window with a wall

A pawn that never moves is a wall. A window has at most one wall, on one of the 12 cells of its
border. Any two men in such a window with few men can be exchanged.
-/

namespace Chess.RegW
open Chess.Low Chess.Reg

/-- All placements of men of the types `ts` in a window with the walls `zs` are connected. -/
def ContW (zs ts : List Nat) : Prop :=
  ∃ p0, Sat (masks ts (avo zs)) p0 ∧ ∀ I : (Nat → Nat) → Prop,
    (∀ p q, (∀ i, i < ts.length → p i = q i) → I p → I q) →
    (∀ p i a, i < ts.length → Sat (masks ts (avo zs)) p → Sat (masks ts (avo zs)) (upd p i a) →
      stp (ts.getD i 0) (p i) a = true → I p → I (upd p i a)) →
    I p0 → ∀ p, Sat (masks ts (avo zs)) p → I p

/-- No wall, or one wall on the border. -/
def okZ (zs : List Nat) : Bool := zs == [] || [0, 1, 2, 3, 4, 7, 8, 11, 12, 13, 14, 15].any fun z => zs == [z]

/-- All contents with at most `c` men, walls counted, and at most `m` bishops of each colour are
connected. -/
def HWw (c m : Nat) : Prop := ∀ zs, okZ zs = true → ∀ n0 n1 n2 n3, n0 + n1 + n2 + n3 + zs.length ≤ c → n2 ≤ m →
  n3 ≤ m → ContW zs (List.replicate n0 0 ++ List.replicate n1 1 ++ List.replicate n2 2 ++ List.replicate n3 3)

theorem _root_.Chess.Reg.Sat.difW {ts : List Nat} {av : Nat} {p : Nat → Nat} (h : Sat (masks ts av) p) :
    Dif ts.length p := by
  intro i hi
  have := (Sat_iff.mp h) i hi
  exact ⟨bit_lt (dom_lt _) this.1, this.2.2⟩

/-- A step in the window is a move on the board. -/
theorem brd_updW {z : Board} {o : Nat} (ho : org o) {ms : List Piece} {p : Nat → Nat}
    (hp : Dif ms.length p) {i a : Nat} (hi : i < ms.length) (hq : Dif ms.length (upd p i a))
    (hz : z (cell o (p i)) = none) :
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
      rw [ite_eq_left rfl, brd_off, hz]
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

/-- Boards with the same labelled men in the window are connected. -/
theorem brd_conn {P : Position → Prop} (hP : QC P) {T : Tm} (hT : T.ok = true) {A : Abs}
    (hA : safeT T A = true) {z : Board} {o : Nat} (ho : org o) {ms : List Piece} {ts : List Nat}
    (hl : ts.length = ms.length) {zs : List Nat} (hW : ∀ i, i < 16 → i ∉ zs → A (cell o i) = FULL)
    (hz : ∀ j, j < 16 → j ∉ zs → z (cell o j) = none) (hzA : Mem A z)
    (hms : ∀ i (h : i < ms.length), okK ms[i].kind = true ∧ ∃ e, ts.getD i 0 = tyk ms[i].kind e)
    (hc : ContW zs ts) {p q : Nat → Nat} (hp : Sat (masks ts (avo zs)) p) (hq : Sat (masks ts (avo zs)) q) :
    Cn P T (brd z o ms p) (brd z o ms q) := by
  have hav : ∀ p, Sat (masks ts (avo zs)) p → ∀ i, i < ms.length → p i ∉ zs := by
    intro p hp i hi
    have h1 := (Sat_iff.mp hp) i (by rw [hl]; exact hi)
    have h16 := bit_lt (dom_lt _) h1.1
    have h2 := h1.2.1
    rw [avo_bit h16] at h2
    simpa using h2
  have hM : ∀ p, Sat (masks ts (avo zs)) p → Mem A (brd z o ms p) := by
    intro p hp s
    have hd := hp.difW
    rw [hl] at hd
    by_cases h3 : ∃ j, j < ms.length ∧ cell o (p j) = s
    · obtain ⟨j, hj, rfl⟩ := h3
      rw [brd_at ho hd hj, hW _ (hd j hj).1 (hav p hp j hj), List.getElem?_eq_getElem hj, full_ok]
      exact (hms j hj).1
    · rw [brd_off fun j hj e => h3 ⟨j, hj, e⟩]; exact hzA s
  have hF : ∀ i, i < 16 → i ∉ zs → T.sq (cell o i) = false := by
    intro i hi hiz
    simp only [safeT, Bool.and_eq_true, beq_iff_eq] at hA
    have h1 := hW i hi hiz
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
  have key : ∀ p, Sat (masks ts (avo zs)) p → Cn P T (brd z o ms p0) (brd z o ms p) := by
    refine hc (fun p => Cn P T (brd z o ms p0) (brd z o ms p)) ?_ ?_ Cn.rfl
    · intro p q h h'
      rw [← brd_ext (p := p) (q := q) (by rwa [← hl])]; exact h'
    · intro p i a hi hp hq hs h
      have dp := hp.difW
      have dq := hq.difW
      rw [hl] at dp dq hi
      have ha : a < 16 := by simpa [upd] using (dq i hi).1
      have haz : a ∉ zs := by simpa [upd] using hav _ hq i hi
      have e := brd_updW (z := z) ho dp hi dq (hz _ (dp i hi).1 (hav p hp i hi))
      have hx := brd_at (z := z) ho dp hi
      rw [List.getElem?_eq_getElem hi] at hx
      have hy : brd z o ms p (cell o a) = none := by
        rw [brd_off, hz a ha haz]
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
        (by rw [← e]; exact safeT_ks hA (hM _ hq)) hx hy (hF a ha haz)
        (fun s h => by simp [full] at h) hg.1 hg.2
  exact (key p hp).symm.trans (key q hq)

/-- The cells of the walls of a window. -/
def zo (wl : Sq → Bool) (o : Nat) : List Nat := (List.range 16).filter fun i => wl (cell o i)

/-- The squares of a window without the walls. -/
def cw (wl : Sq → Bool) (o : Nat) : List Sq := (cells o).filter fun s => !wl s

theorem mem_cw {wl : Sq → Bool} {o : Nat} {s : Sq} : s ∈ cw wl o ↔ s ∈ cells o ∧ wl s = false := by simp [cw]

/-- A window of the board with at most one wall, on its border. -/
structure Og (wl : Sq → Bool) (o : Nat) : Prop where
  org : org o
  z : okZ (zo wl o) = true

/-- The number of men that a window may hold beside its walls. -/
def cap (wl : Sq → Bool) (c o : Nat) : Nat := c - (zo wl o).length

theorem okZ_len1 {zs : List Nat} (h : okZ zs = true) : zs.length ≤ 1 := by
  simp only [okZ, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at h
  rcases h with rfl | ⟨z, -, rfl⟩ <;> simp

def okS : Option Piece → Bool
  | some p => okK p.kind
  | none => false

variable {wl : Sq → Bool}

theorem lst_lenW {b : Board} {o : Nat} (hz : ∀ i, i < 16 → i ∈ zo wl o → typ b o i = 9) :
    (lst b o).length ≤ men b (cw wl o) := by
  have h1 : (lst b o).length = ((List.range 16).filter fun i => decide (typ b o i < 4)).length := by
    apply List.Perm.length_eq
    rw [List.perm_ext_iff_of_nodup (nodup_lst b o) (List.Pairwise.filter _ List.nodup_range)]
    intro i
    simp [mem_lst]
  rw [h1, men, cw, List.countP_filter, cells, List.countP_map, ← List.countP_eq_length_filter]
  apply countP_le_of
  intro i hi h
  have hi := List.mem_range.mp hi
  simp only [Function.comp, decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true'] at h ⊢
  constructor
  · cases hb : b (cell o i) with
    | none => simp [typ, hb] at h
    | some p => rfl
  · cases hw : wl (cell o i) with
    | false => rfl
    | true => rw [hz i hi (by simp [zo, hi, hw])] at h; omega

theorem grp_bisW {b : Board} {o : Nat} (ho : Reg.org o) (hz : ∀ i, i < 16 → i ∈ zo wl o → typ b o i = 9) (e : Bool) :
    (grp b o (if e then 2 else 3)).length ≤ bis b (e == dk (cell o 0)) (cw wl o) := by
  rw [grp, bis, cw, List.countP_filter, cells, List.countP_map, ← List.countP_eq_length_filter]
  apply countP_le_of
  intro i hi h
  have hi := List.mem_range.mp hi
  have hw : wl (cell o i) = false := by
    cases hw : wl (cell o i) with
    | false => rfl
    | true =>
      simp only [hz i hi (by simp [zo, hi, hw]), beq_iff_eq] at h
      cases e <;> simp at h
  simp only [Function.comp, typ, beq_iff_eq, hw, Bool.not_false, Bool.and_true] at h ⊢
  rw [dk_cell ho hi]
  cases hb : b (cell o i) with
  | none => rw [hb] at h; cases e <;> simp at h
  | some p =>
    obtain ⟨c, k⟩ := p
    rw [hb] at h
    cases k <;> cases e <;> cases he : evn i <;> simp [okK, tyk, he] at h <;> simp [isB]

/-- Exchange of two squares of a window with few men. -/
theorem win_sw {P : Position → Prop} (hP : QC P) {T : Tm} (hT : T.ok = true) {A : Abs}
    (hA : safeT T A = true) {c m : Nat} (hc1 : 1 ≤ c) (hc : HWw c m) {o : Nat} (ho : Og wl o)
    (hW : ∀ s, s ∈ cw wl o → A s = FULL) {b : Board} (hb : Mem A b)
    (hZ : ∀ s, s ∈ cells o → wl s = true → okS (b s) = false)
    (h1 : men b (cw wl o) ≤ cap wl c o) (h2 : ∀ e, bis b e (cw wl o) ≤ m) {x y : Sq} (hx : x ∈ cw wl o)
    (hy : y ∈ cw wl o) (hs : swOK b x y) : Cn P T b (sw b x y) := by
  obtain ⟨ho, hoz⟩ := ho
  rw [mem_cw] at hx hy
  obtain ⟨hx, hxw⟩ := hx
  obtain ⟨hy, hyw⟩ := hy
  obtain ⟨u, hu, rfl⟩ := mem_cells.mp hx
  obtain ⟨v, hv, rfl⟩ := mem_cells.mp hy
  let zs := zo wl o
  have hzs : ∀ i, i < 16 → (i ∈ zs ↔ wl (cell o i) = true) := fun i hi => by simp [zs, zo, hi]
  have hW' : ∀ i, i < 16 → i ∉ zs → A (cell o i) = FULL := fun i hi h =>
    hW _ (mem_cw.mpr ⟨mem_cells.mpr ⟨i, hi, rfl⟩, by simpa [hzs i hi] using h⟩)
  have huz : u ∉ zs := by simpa [hzs u hu] using hxw
  have hvz : v ∉ zs := by simpa [hzs v hv] using hyw
  -- the men and their cells
  let L := lst b o
  let ms : List Piece := L.map fun i => (b (cell o i)).getD ⟨.white, .rook⟩
  let ts : List Nat := L.map (typ b o)
  let p : Nat → Nat := fun i => L.getD i 0
  let σ : Nat → Nat := fun i => if i = u then v else if i = v then u else i
  let z : Board := fun s => if s ∈ cw wl o then none else b s
  have hlm : ms.length = L.length := by simp [ms]
  have hlt : ts.length = L.length := by simp [ts]
  have hb' : ∀ i, i < 16 → i ∉ zs → ∀ q, b (cell o i) = some q → okK q.kind = true := by
    intro i hi hiz q hq
    have := hb (cell o i)
    rw [hW' i hi hiz, hq, full_ok] at this
    exact this
  have hbz : ∀ i, i < 16 → i ∈ zs → typ b o i = 9 := by
    intro i hi hiz
    have := hZ (cell o i) (mem_cells.mpr ⟨i, hi, rfl⟩) ((hzs i hi).mp hiz)
    unfold typ
    cases hq : b (cell o i) with
    | none => rfl
    | some q => rw [hq] at this; simp only [okS] at this; simp [this]
  have hL : ∀ i, i ∈ L ↔ i < 16 ∧ i ∉ zs ∧ (b (cell o i)).isSome = true := by
    intro i
    rw [mem_lst]
    constructor
    · rintro ⟨h, h'⟩
      refine ⟨h, fun hz => ?_, ?_⟩
      · rw [hbz i h hz] at h'; omega
      cases hq : b (cell o i) with
      | none => simp [typ, hq] at h'
      | some q => rfl
    · rintro ⟨h, hz, h'⟩
      refine ⟨h, ?_⟩
      cases hq : b (cell o i) with
      | none => simp [hq] at h'
      | some q => simp [typ, hq, hb' i h hz q hq, tyk_lt]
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
  have hσz : ∀ i, i < 16 → i ∉ zs → σ i ∉ zs := by
    intro i _ hi; simp only [σ]; split
    · exact hvz
    · split
      · exact huz
      · exact hi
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
    have := ((hL _).mp (hpL i hi)).2.2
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
    rw [ite_eq_left (hb' _ ((hL _).mp (hpL i hi)).1 ((hL _).mp (hpL i hi)).2.1 _ (hmsi i hi))]
  have hdom : ∀ i, i < 16 → ∀ k e, (dom (tyk k e)).testBit i =
      match k with | .bishop => evn i == e | _ => true := by
    have : ∀ i, i < 16 → ∀ k ∈ [Kind.pawn, .knight, .bishop, .rook, .queen, .king],
        ∀ e ∈ [true, false], (dom (tyk k e)).testBit i =
          match k with | .bishop => evn i == e | _ => true := by decide
    intro i hi k e
    exact this i hi k (by cases k <;> simp) e (by cases e <;> simp)
  have hsat : ∀ q : Nat → Nat, (∀ i, i < 16 → q i < 16) → (∀ i, i < 16 → i ∉ zs → q i ∉ zs) → (∀ i j, q i = q j → i = j) →
      (∀ i (hi : i < L.length), (ms[i]'(by rw [hlm]; exact hi)).kind = .bishop →
        evn (q (p i)) = evn (p i)) → Sat (masks ts (avo zs)) (fun i => q (p i)) := by
    intro q h16 hqz hi hq i hi'
    have hi' : i < L.length := by simpa [masks, hlt] using hi'
    have hp16 := ((hL _).mp (hpL i hi')).1
    refine ⟨?_, fun j hj e => hinj i j hi' hj (hi _ _ e)⟩
    rw [masks_get (by rw [hlt]; exact hi'), Nat.testBit_and, hty i hi', hdom _ (h16 _ hp16),
      Bool.and_eq_true]
    constructor
    · have := hq i hi'
      cases hk : (ms[i]'(by rw [hlm]; exact hi')).kind <;> simp only
      rw [this hk]; simp
    · rw [avo_bit (h16 _ hp16)]
      simpa using hqz _ hp16 ((hL _).mp (hpL i hi')).2.1
  have s1 : Sat (masks ts (avo zs)) p := hsat (fun i => i) (fun _ h => h) (fun _ _ h => h) (fun _ _ h => h) (fun _ _ _ => rfl)
  have s2 : Sat (masks ts (avo zs)) (fun i => σ (p i)) := by
    refine hsat σ hσ16 hσz hσi fun i hi hk => ?_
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
      have hd := s1.difW
      rw [hlt, ← hlm] at hd
      rw [brd_at ho hd hj, hmsi j (by rw [← hlm]; exact hj), List.getElem?_eq_getElem hj]
    · rw [brd_off fun j hj e => h3 ⟨j, hj, e⟩]
      simp only [z]; split
      · rename_i hs'
        obtain ⟨hs', hsw⟩ := mem_cw.mp hs'
        obtain ⟨i, hi, rfl⟩ := mem_cells.mp hs'
        have hiz : i ∉ zs := by simpa [hzs i hi] using hsw
        cases hq : b (cell o i) with
        | none => rfl
        | some q =>
          exfalso
          obtain ⟨j, hj, e⟩ := hLp i ((hL i).mpr ⟨hi, hiz, by simp [hq]⟩)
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
      have hd := s2.difW
      rw [hlt, ← hlm] at hd
      have := brd_at (z := z) ho hd hj
      have hj' : j < L.length := by rw [← hlm]; exact hj
      rw [this, hswc _ ((hL _).mp (hpL j hj')).1, hmsi j hj', List.getElem?_eq_getElem hj]
    · rw [brd_off fun j hj e => h3 ⟨j, hj, e⟩]
      simp only [z]; split
      · rename_i hs'
        obtain ⟨hs', hsw⟩ := mem_cw.mp hs'
        obtain ⟨i, hi, rfl⟩ := mem_cells.mp hs'
        have hiz : i ∉ zs := by simpa [hzs i hi] using hsw
        have h5 := hswc (σ i) (hσ16 i hi)
        rw [hσσ] at h5
        rw [h5]
        cases hq : b (cell o (σ i)) with
        | none => rfl
        | some q =>
          exfalso
          obtain ⟨j, hj, e⟩ := hLp (σ i) ((hL _).mpr ⟨hσ16 i hi, hσz i hi hiz, by simp [hq]⟩)
          exact h3 ⟨j, by rw [hlm]; exact hj, by rw [e, hσσ]⟩
      · rename_i hs'
        have h6 : s ≠ cell o u := by rintro rfl; exact hs' (mem_cw.mpr ⟨hx, hxw⟩)
        have h7 : s ≠ cell o v := by rintro rfl; exact hs' (mem_cw.mpr ⟨hy, hyw⟩)
        simp [sw, h6, h7]
  have hC : ContW zs ts := by
    show ContW zs ((lst b o).map (typ b o))
    rw [lst_typ]
    apply hc _ hoz
    · have h3 := lst_lenW hbz
      have h4 : (zo wl o).length ≤ 1 := okZ_len1 hoz
      simp only [lst, List.length_append] at h3
      simp only [cap] at h1
      omega
    · exact Nat.le_trans (grp_bisW (b := b) ho hbz true) (h2 _)
    · exact Nat.le_trans (grp_bisW (b := b) ho hbz false) (h2 _)
  have hzA : Mem A z := by
    intro s
    simp only [z]; split
    · rename_i hs'
      rw [hW s hs']; decide
    · exact hb s
  have := brd_conn hP hT hA (z := z) (ms := ms) (ts := ts) ho (by rw [hlt, hlm]) hW'
    (fun j hj hjz => by simp only [z]; rw [ite_eq_left (mem_cw.mpr ⟨mem_cells.mpr ⟨j, hj, rfl⟩, by simpa [hzs j hj] using hjz⟩)]) hzA
    (fun i hi => by
      have hi' : i < L.length := by rw [← hlm]; exact hi
      exact ⟨hb' _ ((hL _).mp (hpL i hi')).1 ((hL _).mp (hpL i hi')).2.1 _ (hmsi i hi'), _, hty i hi'⟩) hC s1 s2
  rwa [e1, e2] at this


end Chess.RegW
