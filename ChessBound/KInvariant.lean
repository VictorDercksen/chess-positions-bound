import ChessBound.Invariant
import ChessBound.KInvLocal
/-!
# Every reachable position satisfies condition K

Induction over moves. A capture by a pawn adds one crossing to the boundary between the two files
and costs one capture; a capture of a pawn by a piece costs one capture on the file; all other
moves keep the columns, except that a promoting pawn leaves the end of its column.
-/

namespace Chess

/-! ## Local steps for columns of bounded length -/

theorem loc_step {l1 l2 : List Color} (h : l1.length + l2.length ≤ 5) (c : Color) (l r : Edge) :
    locChk l1 l2 c l r = true := by
  have h1 := loc_all
  rw [List.all_eq_true] at h1
  have h2 := h1 l1 (mem_cwords (by omega))
  rw [List.all_eq_true] at h2
  have h3 := h2 l2 (mem_cwords (by omega))
  rw [List.all_eq_true] at h3
  have h4 := h3 c (by cases c <;> simp)
  rw [List.all_eq_true] at h4
  have h5 := h4 l (Edge.mem_all l)
  rw [List.all_eq_true] at h5
  exact h5 r (Edge.mem_all r)

/-- A pawn of color `c` left the column `w`, which became `w'`. -/
def Dep (c : Color) (w w' : List Color) : Prop :=
  ∀ l r, X w' l (r.add c true) ≤ X w l r ∧ X w' (l.add c false) r ≤ X w l r

/-- A pawn of color `c` arrived. -/
def Arr (c : Color) (w w' : List Color) : Prop :=
  ∀ l r, X w' (l.add c true) r ≤ X w l r ∧ X w' l (r.add c false) ≤ X w l r

theorem loc_spec {l1 l2 : List Color} (h : l1.length + l2.length ≤ 5) (c : Color) :
    (∀ l r, X (l1 ++ l2) l r ≤ X (l1 ++ c :: l2) l r + 1) ∧
    Dep c (l1 ++ c :: l2) (l1 ++ l2) ∧ Arr c (l1 ++ c.opp :: l2) (l1 ++ c :: l2) ∧
    Arr c (l1 ++ l2) (l1 ++ c :: l2) := by
  have key := fun l r => loc_step h c l r
  simp only [locChk, Bool.and_eq_true] at key
  refine ⟨fun l r => ?_, fun l r => ⟨?_, ?_⟩, fun l r => ⟨?_, ?_⟩, fun l r => ⟨?_, ?_⟩⟩
  · exact Nat.le_of_ble_eq_true (key l r).1.1.1.1.1.1
  · exact Nat.le_of_ble_eq_true (key l r).1.1.1.1.1.2
  · exact Nat.le_of_ble_eq_true (key l r).1.1.1.1.2
  · exact Nat.le_of_ble_eq_true (key l r).1.1.1.2
  · exact Nat.le_of_ble_eq_true (key l r).1.1.2
  · exact Nat.le_of_ble_eq_true (key l r).1.2
  · exact Nat.le_of_ble_eq_true (key l r).2

theorem pass_spec {w : List Color} (h : w.length ≤ 6) (c : Color) : Arr c w w := by
  intro l r
  have h1 := pass_all
  rw [List.all_eq_true] at h1
  have h2 := h1 w (mem_cwords h)
  rw [List.all_eq_true] at h2
  have h3 := h2 c (by cases c <;> simp)
  rw [List.all_eq_true] at h3
  have h4 := h3 l (Edge.mem_all l)
  rw [List.all_eq_true] at h4
  have h5 := h4 r (Edge.mem_all r)
  simp only [locPass, Bool.and_eq_true] at h5
  exact ⟨Nat.le_of_ble_eq_true h5.1, Nat.le_of_ble_eq_true h5.2⟩

theorem promo_spec {w : List Color} (h : w.length ≤ 5) (l r : Edge) :
    X w l r ≤ X (w ++ [.white]) l r ∧ X w l r ≤ X (.black :: w) l r := by
  have h1 := promo_all
  rw [List.all_eq_true] at h1
  have h2 := h1 w (mem_cwords h)
  rw [List.all_eq_true] at h2
  have h4 := h2 l (Edge.mem_all l)
  rw [List.all_eq_true] at h4
  have h5 := h4 r (Edge.mem_all r)
  simp only [locPromo, Bool.and_eq_true] at h5
  exact ⟨Nat.le_of_ble_eq_true h5.1, Nat.le_of_ble_eq_true h5.2⟩

/-! ## Steps for all eight columns -/

theorem KCol.mono {w : Fin 8 → List Color} {n n' : Nat} (h : KCol w n) (hn : n ≤ n') :
    KCol w n' := by
  obtain ⟨e, h0, h8, hs⟩ := h
  exact ⟨e, h0, h8, Nat.le_trans hs hn⟩

/-- One column changes without a crossing. -/
theorem KCol.one {w w' : Fin 8 → List Color} {n d : Nat} (i : Fin 8)
    (ho : ∀ j, j ≠ i → w' j = w j) (h : ∀ l r, X (w' i) l r ≤ X (w i) l r + d)
    (hK : KCol w n) : KCol w' (n + d) := by
  obtain ⟨e, h0, h8, hs⟩ := hK
  refine ⟨e, h0, h8, ?_⟩
  have h1 := sum_update (List.finRange 8)
    (fun i => kcost (w' i) (e i.val) (e (i.val + 1)))
    (fun i => kcost (w i) (e i.val) (e (i.val + 1))) i (List.nodup_finRange 8)
    (List.mem_finRange i) (fun j hj => by simp only [ho j hj])
  have h2 := h (e i.val) (e (i.val + 1))
  simp only [kcost] at *
  omega

theorem Edge.cost_add (e : Edge) (c : Color) (r : Bool) : (e.add c r).cost ≤ e.cost + 1 := by
  cases e <;> simp [Edge.add, Edge.cost]

theorem sum_update2 (f g : Fin 8 → Nat) {i j : Fin 8} (hij : i ≠ j)
    (h : ∀ k, k ≠ i → k ≠ j → f k = g k) :
    ((List.finRange 8).map f).sum + g i + g j = ((List.finRange 8).map g).sum + f i + f j := by
  have h1 := sum_update (List.finRange 8) f (fun k => if k = i then g i else f k) i
    (List.nodup_finRange 8) (List.mem_finRange i) (fun k hk => by simp [hk])
  have h2 := sum_update (List.finRange 8) (fun k => if k = i then g i else f k) g j
    (List.nodup_finRange 8) (List.mem_finRange j) (fun k hk => by
      by_cases e : k = i
      · simp [e]
      · simp [e, h k e hk])
  simp only [ite_true, hij.symm, ite_false] at h1 h2
  omega

/-- A pawn crosses the boundary between the files `i` and `i + 1 = j`. -/
theorem KCol.cross {w w' : Fin 8 → List Color} {n : Nat} {i j : Fin 8} (hij : i.val + 1 = j.val)
    (c : Color) (rt : Bool) (ho : ∀ k, k ≠ i → k ≠ j → w' k = w k)
    (hi : ∀ l r, X (w' i) l (r.add c rt) ≤ X (w i) l r)
    (hj : ∀ l r, X (w' j) (l.add c rt) r ≤ X (w j) l r)
    (hK : KCol w n) : KCol w' (n + 1) := by
  obtain ⟨e, h0, h8, hs⟩ := hK
  let e' : Nat → Edge := fun k => if k = j.val then (e k).add c rt else e k
  have en : ∀ k, k ≠ j.val → e' k = e k := fun k hk => by simp only [e', hk, ite_false]
  have ej : e' j.val = (e j.val).add c rt := by simp only [e', ite_true]
  refine ⟨e', by rw [en _ (by omega), h0], by rw [en _ (by omega), h8], ?_⟩
  have h1 := sum_update2 (fun i => kcost (w' i) (e' i.val) (e' (i.val + 1)))
    (fun i => kcost (w i) (e i.val) (e (i.val + 1))) (i := i) (j := j)
    (by intro e; rw [e] at hij; omega) (fun k hk1 hk2 => by
      have a1 : k.val ≠ j.val := fun e => hk2 (Fin.ext e)
      have a2 : k.val + 1 ≠ j.val := fun e => hk1 (Fin.ext (by omega))
      simp only [ho k hk1 hk2, en _ a1, en _ a2])
  have h2 := hi (e i.val) (e j.val)
  have h3 := hj (e j.val) (e (j.val + 1))
  have h4 := (e j.val).cost_add c rt
  simp only [kcost, hij, ej, en i.val (by omega), en (j.val + 1) (by omega)] at *
  omega

/-- A pawn of color `c` captures from file `i` to a neighbouring file `j`. -/
theorem KCol.capture {w w' : Fin 8 → List Color} {n : Nat} {i j : Fin 8}
    (hij : i.val + 1 = j.val ∨ j.val + 1 = i.val) {c : Color}
    (ho : ∀ k, k ≠ i → k ≠ j → w' k = w k)
    (hi : Dep c (w i) (w' i)) (hj : Arr c (w j) (w' j)) (hK : KCol w n) : KCol w' (n + 1) := by
  rcases hij with h | h
  · exact hK.cross h c true ho (fun l r => (hi l r).1) (fun l r => (hj l r).1)
  · exact hK.cross h c false (fun k h1 h2 => ho k h2 h1) (fun l r => (hj l r).2)
      (fun l r => (hi l r).2)

/-! ## Columns of a board -/

theorem filterMap_cell (l1 l2 : List (Option Piece)) (v : Option Piece) :
    (l1 ++ v :: l2).filterMap pawnColor =
      l1.filterMap pawnColor ++ ((pawnColor v).toList ++ l2.filterMap pawnColor) := by
  rw [List.filterMap_append, List.filterMap_cons]
  cases pawnColor v <;> rfl

theorem column_off {b b' : Board} {f : Fin 8} (h : ∀ t, fileOf t = f → b' t = b t) :
    column b' f = column b f := by
  unfold column fileCells
  congr 1
  apply List.map_congr_left
  intro r _
  apply h
  apply Fin.ext
  simp only [fileOf, file]
  omega

/-- The column through a square, split at this square. -/
theorem column_split (b : Board) (s : Sq) : ∃ l1 l2,
    column b (fileOf s) = l1 ++ ((pawnColor (b s)).toList ++ l2) ∧
    ∀ v, column (setSq b s v) (fileOf s) = l1 ++ ((pawnColor v).toList ++ l2) := by
  obtain ⟨l1, l2, h⟩ := cells_split b s
  refine ⟨l1.filterMap pawnColor, l2.filterMap pawnColor, ?_, fun v => ?_⟩
  · have := h (b s)
    rw [setSq_self] at this
    unfold column
    rw [this, filterMap_cell]
  · unfold column
    rw [h v, filterMap_cell]

theorem column_setSq_ne (b : Board) (s : Sq) (v : Option Piece) {f : Fin 8} (h : f ≠ fileOf s) :
    column (setSq b s v) f = column b f :=
  column_off fun _ ht => setSq_ne _ _ fun e => h (by rw [← ht, e])

theorem column_same {b : Board} {s : Sq} {v : Option Piece} (h : pawnColor v = pawnColor (b s)) :
    column (setSq b s v) = column b := by
  funext f
  by_cases hf : f = fileOf s
  · subst hf
    obtain ⟨l1, l2, h1, h2⟩ := column_split b s
    rw [h1, h2, h]
  · exact column_setSq_ne b s v hf

/-- Two boards that agree off two vertically adjacent squares. -/
theorem column_adj {b b' : Board} {s t : Sq} (hf : file t = file s) (hr : rank t = rank s + 1)
    (hb : ∀ u, u ≠ s → u ≠ t → b' u = b u) :
    ∃ l1 l2, (rank s = 0 → l1 = []) ∧ (rank s = 6 → l2 = []) ∧
      column b (fileOf s) = l1 ++ ((pawnColor (b s)).toList ++ ((pawnColor (b t)).toList ++ l2)) ∧
      column b' (fileOf s) =
        l1 ++ ((pawnColor (b' s)).toList ++ ((pawnColor (b' t)).toList ++ l2)) ∧
      ∀ g, g ≠ fileOf s → column b' g = column b g := by
  obtain ⟨l1, l2, h1, h2, h⟩ := cells_adj b s t hf hr
  refine ⟨l1.filterMap pawnColor, l2.filterMap pawnColor, fun e => by rw [h1 e]; rfl,
    fun e => by rw [h2 e]; rfl, ?_, ?_, ?_⟩
  · unfold column
    rw [h b fun _ _ _ => rfl, filterMap_cell, List.filterMap_cons]
    cases pawnColor (b t) <;> rfl
  · unfold column
    rw [h b' hb, filterMap_cell, List.filterMap_cons]
    cases pawnColor (b' t) <;> rfl
  · intro g hg
    apply column_off
    intro u hu
    apply hb
    · rintro rfl; exact hg hu.symm
    · rintro rfl; exact hg (hu.symm.trans (Fin.ext hf))

/-- No pawns on the first and last rank: at most six pawns on a file. -/
theorem column_len {b : Board} (h : ∀ s c, b s = some ⟨c, .pawn⟩ → 1 ≤ rank s ∧ rank s ≤ 6)
    (f : Fin 8) : (column b f).length ≤ 6 := by
  have hn : ∀ s, ¬(1 ≤ rank s ∧ rank s ≤ 6) → pawnColor (b s) = none := by
    intro s hs
    cases hb : b s with
    | none => rfl
    | some q =>
      obtain ⟨c, k⟩ := q
      cases k <;> first | rfl | exact absurd (h s c hb) hs
  have e : fileCells b f = b ⟨8 * 0 + f.val, by omega⟩ ::
      ([1, 2, 3, 4, 5, 6].map fun r : Fin 8 => b ⟨8 * r.val + f.val, by omega⟩) ++
        [b ⟨8 * 7 + f.val, by omega⟩] := rfl
  unfold column
  rw [e, List.filterMap_append, List.filterMap_cons, hn _ (by simp only [rank]; omega),
    List.filterMap_cons, hn _ (by simp only [rank]; omega)]
  simp only [List.filterMap_nil, List.append_nil]
  exact Nat.le_trans (List.length_filterMap_le _ _) (by simp)

theorem pawnColor_ne {c : Color} {k : Kind} (h : k ≠ .pawn) : pawnColor (some ⟨c, k⟩) = none := by
  cases k <;> first | rfl | exact absurd rfl h

theorem pawnColor_pawn (c : Color) : pawnColor (some ⟨c, .pawn⟩) = some c := rfl

/-! ## Moves -/

/-- Condition K for a placement. -/
def KB (b : Board) : Prop := ∃ n, men b + n = 32 ∧ KCol (column b) n

/-- A man other than a pawn moves, possibly with a capture. -/
theorem KB.piece {b : Board} {s d : Sq} {q q' : Piece} (hK : KB b)
    (hr : ∀ s c, b s = some ⟨c, .pawn⟩ → 1 ≤ rank s ∧ rank s ≤ 6)
    (hs : b s = some q) (hq : q.kind ≠ .pawn) (hq' : q'.kind ≠ .pawn) (hne : s ≠ d) :
    KB (mv b s d q') := by
  obtain ⟨n, hn, hK⟩ := hK
  have hm := mv_men (b := b) (s := s) (q := q') (by rw [hs]; rfl) hne
  have h1 : column (setSq b s none) = column b :=
    column_same (by rw [hs]; exact (pawnColor_ne hq).symm)
  have hd : setSq b s none d = b d := setSq_ne _ _ hne.symm
  have hnew : pawnColor (some q') = none := pawnColor_ne hq'
  cases hp : pawnColor (b d) with
  | none =>
    refine ⟨n + (b d).isSome.toNat, by omega, ?_⟩
    have h2 : column (mv b s d q') = column b := by
      unfold mv
      rw [column_same (by rw [hnew, hd, hp]), h1]
    rw [h2]
    exact hK.mono (by omega)
  | some c =>
    have hsome : (b d).isSome = true := by
      cases h : b d with
      | none => rw [h] at hp; cases hp
      | some _ => rfl
    rw [hsome] at hm
    refine ⟨n + 1, by simp only [Bool.toNat_true] at hm; omega, ?_⟩
    obtain ⟨l1, l2, e1, e2⟩ := column_split (setSq b s none) d
    rw [h1, hd, hp] at e1
    have e2 := e2 (some q')
    rw [hnew] at e2
    have hl := column_len hr (fileOf d)
    simp only [Option.toList, List.singleton_append, List.nil_append] at e1 e2
    rw [e1] at hl
    simp only [List.length_append, List.length_cons] at hl
    apply KCol.one (fileOf d) _ _ hK
    · intro j hj
      unfold mv
      rw [column_setSq_ne _ _ _ hj, h1]
    · intro l r
      show X (column (setSq (setSq b s none) d (some q')) _) l r ≤ _
      rw [e2, e1]
      exact (loc_spec (by omega) c).1 l r

theorem mv_quiet_men {b : Board} {s d : Sq} {q q' : Piece} (hs : b s = some q) (hd : b d = none)
    (hne : s ≠ d) : men (mv b s d q') = men b := by
  have hm := mv_men (b := b) (s := s) (q := q') (by rw [hs]; rfl) hne
  rw [hd] at hm
  exact hm

/-- A pawn advances one square without promoting: the columns are unchanged. -/
theorem column_push {b : Board} {c : Color} {s d : Sq} (hs : b s = some ⟨c, .pawn⟩)
    (hd : b d = none) (h : shift s (0, fwd c) = some d) :
    column (mv b s d ⟨c, .pawn⟩) = column b := by
  rw [shift_eq] at h
  have hne : s ≠ d := by rintro rfl; rw [hs] at hd; cases hd
  have hsrc := mv_src b ⟨c, .pawn⟩ hne
  have hdst := mv_dst b s d ⟨c, .pawn⟩
  have hoff : ∀ u, u ≠ s → u ≠ d → mv b s d ⟨c, .pawn⟩ u = b u := fun u h1 h2 => mv_ne _ _ h1 h2
  funext f
  cases c with
  | white =>
    simp only [fwd] at h
    obtain ⟨l1, l2, -, -, e1, e2, e3⟩ := column_adj (b' := mv b s d ⟨.white, .pawn⟩)
      (s := s) (t := d) (by omega) (by omega) hoff
    by_cases hf : f = fileOf s
    · subst hf; rw [e1, e2, hsrc, hdst, hs, hd]; rfl
    · exact e3 f hf
  | black =>
    simp only [fwd] at h
    obtain ⟨l1, l2, -, -, e1, e2, e3⟩ := column_adj (b' := mv b s d ⟨.black, .pawn⟩)
      (s := d) (t := s) (by omega) (by omega) (fun u h1 h2 => hoff u h2 h1)
    by_cases hf : f = fileOf d
    · subst hf; rw [e1, e2, hsrc, hdst, hs, hd]; rfl
    · exact e3 f hf

/-- A pawn advances to the last rank and promotes. -/
theorem KB.promo {b : Board} {c : Color} {s d : Sq} {k : Kind} (hK : KB b)
    (hr : ∀ s c, b s = some ⟨c, .pawn⟩ → 1 ≤ rank s ∧ rank s ≤ 6)
    (hs : b s = some ⟨c, .pawn⟩) (hd : b d = none) (h : shift s (0, fwd c) = some d)
    (hk : k ≠ .pawn) (hl : rank d = lastRank c) : KB (mv b s d ⟨c, k⟩) := by
  obtain ⟨n, hn, hK⟩ := hK
  rw [shift_eq] at h
  have hne : s ≠ d := by rintro rfl; rw [hs] at hd; cases hd
  refine ⟨n + 0, by rw [mv_quiet_men hs hd hne]; exact hn, ?_⟩
  have hsrc := mv_src b ⟨c, k⟩ hne
  have hdst := mv_dst b s d ⟨c, k⟩
  have hoff : ∀ u, u ≠ s → u ≠ d → mv b s d ⟨c, k⟩ u = b u := fun u h1 h2 => mv_ne _ _ h1 h2
  cases c with
  | white =>
    simp only [fwd, lastRank] at h hl
    obtain ⟨l1, l2, -, h2, e1, e2, e3⟩ := column_adj (b' := mv b s d ⟨.white, k⟩)
      (s := s) (t := d) (by omega) (by omega) hoff
    rw [h2 (by omega)] at e1 e2
    rw [hs, hd, pawnColor_pawn] at e1
    rw [hsrc, hdst, pawnColor_ne hk] at e2
    simp only [pawnColor, Option.toList, List.append_nil] at e1 e2
    have hlen := column_len hr (fileOf s)
    rw [e1, List.length_append, List.length_singleton] at hlen
    refine hK.one (fileOf s) e3 fun l r => ?_
    rw [e1, e2]
    exact (promo_spec (by omega) l r).1
  | black =>
    simp only [fwd, lastRank] at h hl
    obtain ⟨l1, l2, h1, -, e1, e2, e3⟩ := column_adj (b' := mv b s d ⟨.black, k⟩)
      (s := d) (t := s) (by omega) (by omega) (fun u h1 h2 => hoff u h2 h1)
    rw [h1 (by omega)] at e1 e2
    rw [hs, hd, pawnColor_pawn] at e1
    rw [hsrc, hdst, pawnColor_ne hk] at e2
    simp only [pawnColor, Option.toList, List.nil_append, List.singleton_append] at e1 e2
    have hlen := column_len hr (fileOf d)
    rw [e1, List.length_cons] at hlen
    refine hK.one (fileOf d) e3 fun l r => ?_
    rw [e1, e2]
    exact (promo_spec (by omega) l r).2

theorem files_adj {c : Color} {s d : Sq}
    (h : shift s (1, fwd c) = some d ∨ shift s (-1, fwd c) = some d) :
    ((fileOf s).val + 1 = (fileOf d).val ∨ (fileOf d).val + 1 = (fileOf s).val) ∧
      fileOf d ≠ fileOf s ∧ (rank d : Int) = rank s + fwd c := by
  have h' : ((file s + 1 = file d ∨ file d + 1 = file s)) ∧ (rank d : Int) = rank s + fwd c := by
    rcases h with h | h <;> rw [shift_eq] at h <;> simp only at h <;> omega
  refine ⟨h'.1, fun e => ?_, h'.2⟩
  have := congrArg Fin.val e
  simp only [fileOf] at this
  omega

/-- The file of departure when a pawn leaves its square. -/
theorem dep_src {b : Board} {c : Color} {s : Sq}
    (hr : ∀ s c, b s = some ⟨c, .pawn⟩ → 1 ≤ rank s ∧ rank s ≤ 6)
    (hs : b s = some ⟨c, .pawn⟩) :
    Dep c (column b (fileOf s)) (column (setSq b s none) (fileOf s)) := by
  obtain ⟨l1, l2, e1, e2⟩ := column_split b s
  have e2 := e2 none
  rw [hs, pawnColor_pawn] at e1
  simp only [pawnColor, Option.toList, List.singleton_append, List.nil_append] at e1 e2
  have hlen := column_len hr (fileOf s)
  rw [e1, List.length_append, List.length_cons] at hlen
  rw [e1, e2]
  exact (loc_spec (by omega) c).2.1

/-- Capture by a pawn, possibly with promotion. -/
theorem KB.pawnCapture {b : Board} {c : Color} {s d : Sq} {k k' : Kind} (hK : KB b)
    (hr : ∀ s c, b s = some ⟨c, .pawn⟩ → 1 ≤ rank s ∧ rank s ≤ 6)
    (hr' : ∀ u c', mv b s d ⟨c, k⟩ u = some ⟨c', .pawn⟩ → 1 ≤ rank u ∧ rank u ≤ 6)
    (hs : b s = some ⟨c, .pawn⟩) (hd : b d = some ⟨c.opp, k'⟩)
    (h : shift s (1, fwd c) = some d ∨ shift s (-1, fwd c) = some d)
    (hk : Arrives c d k) : KB (mv b s d ⟨c, k⟩) := by
  obtain ⟨n, hn, hK⟩ := hK
  obtain ⟨hf, hfne, -⟩ := files_adj h
  have hne : s ≠ d := by rintro rfl; exact hfne rfl
  have hm := mv_men (b := b) (s := s) (q := ⟨c, k⟩) (by rw [hs]; rfl) hne
  rw [hd] at hm
  simp only [Option.isSome_some, Bool.toNat_true] at hm
  refine ⟨n + 1, by omega, ?_⟩
  apply KCol.capture hf (c := c) _ _ _ hK
  · intro g h1 h2
    unfold mv
    rw [column_setSq_ne _ _ _ h2, column_setSq_ne _ _ _ h1]
  · unfold mv
    rw [column_setSq_ne _ _ _ hfne.symm]
    exact dep_src hr hs
  · obtain ⟨l1, l2, e1, e2⟩ := column_split (setSq b s none) d
    have e2 : column (mv b s d ⟨c, k⟩) (fileOf d) = _ := e2 (some ⟨c, k⟩)
    rw [column_setSq_ne _ _ _ hfne, setSq_ne _ _ hne.symm, hd] at e1
    have hl1 := column_len hr (fileOf d)
    have hl2 := column_len hr' (fileOf d)
    rcases hk with ⟨rfl, -⟩ | ⟨hp, hlast⟩
    · rw [pawnColor_pawn] at e2
      by_cases hk' : k' = .pawn
      · subst hk'
        rw [pawnColor_pawn] at e1
        simp only [Option.toList, List.singleton_append] at e1 e2
        rw [e1, List.length_append, List.length_cons] at hl1
        rw [e1, e2]
        exact (loc_spec (by omega) c).2.2.1
      · rw [pawnColor_ne hk'] at e1
        simp only [Option.toList, List.singleton_append, List.nil_append] at e1 e2
        rw [e2, List.length_append, List.length_cons] at hl2
        rw [e1, e2]
        exact (loc_spec (by omega) c).2.2.2
    · have hk' : k' ≠ .pawn := by
        rintro rfl
        have := hr _ _ hd
        cases c <;> simp only [lastRank] at hlast <;> omega
      rw [pawnColor_ne hk'] at e1
      rw [pawnColor_ne (promo_ne hp)] at e2
      rw [e1] at hl1
      rw [e1, e2]
      exact pass_spec hl1 c

theorem setSq_comm (b : Board) {s t : Sq} (h : s ≠ t) (v w : Option Piece) :
    setSq (setSq b s v) t w = setSq (setSq b t w) s v := by
  funext u
  simp only [setSq]
  by_cases h1 : u = t
  · subst h1; simp [h.symm]
  · simp [h1]

/-- Capture en passant; the captured pawn stands beside the source square. -/
theorem KB.enPassant {b : Board} {c : Color} {s d cap : Sq} (hK : KB b)
    (hr : ∀ s c, b s = some ⟨c, .pawn⟩ → 1 ≤ rank s ∧ rank s ≤ 6)
    (hs : b s = some ⟨c, .pawn⟩) (hd : b d = none) (hc : b cap = some ⟨c.opp, .pawn⟩)
    (hcf : file cap = file d) (hcr : rank cap = rank s)
    (h : shift s (1, fwd c) = some d ∨ shift s (-1, fwd c) = some d) :
    KB (mv (setSq b cap none) s d ⟨c, .pawn⟩) := by
  obtain ⟨n, hn, hK⟩ := hK
  obtain ⟨hf, hfne, hrd⟩ := files_adj h
  have hne : s ≠ d := by rintro rfl; exact hfne rfl
  have hfc : fileOf cap = fileOf d := Fin.ext hcf
  have hsc : s ≠ cap := by rintro rfl; exact hfne hfc.symm
  have hdc : d ≠ cap := by rintro rfl; rw [hd] at hc; cases hc
  have hm1 := (rm_pawn hc c).2.2.2
  have hm2 := mv_quiet_men (b := setSq b cap none) (q' := ⟨c, .pawn⟩)
    (by rw [setSq_ne _ _ hsc, hs]) (by rw [setSq_ne _ _ hdc, hd]) hne
  refine ⟨n + 1, by omega, ?_⟩
  have e0 : mv (setSq b cap none) s d ⟨c, .pawn⟩ =
      setSq (setSq (setSq b s none) cap none) d (some ⟨c, .pawn⟩) := by
    unfold mv; rw [setSq_comm b hsc.symm]
  rw [e0]
  have hb : ∀ u, u ≠ cap → u ≠ d →
      setSq (setSq (setSq b s none) cap none) d (some ⟨c, .pawn⟩) u = setSq b s none u :=
    fun u h1 h2 => by rw [setSq_ne _ _ h2, setSq_ne _ _ h1]
  have v1 : setSq (setSq (setSq b s none) cap none) d (some ⟨c, .pawn⟩) cap = none := by
    rw [setSq_ne _ _ hdc.symm, setSq_same]
  have v2 : setSq (setSq (setSq b s none) cap none) d (some ⟨c, .pawn⟩) d = some ⟨c, .pawn⟩ :=
    setSq_same ..
  have v3 : setSq b s none cap = some ⟨c.opp, .pawn⟩ := by rw [setSq_ne _ _ hsc.symm, hc]
  have v4 : setSq b s none d = none := by rw [setSq_ne _ _ hne.symm, hd]
  -- the target file: an enemy pawn is replaced, whichever of the two squares is lower
  have key : ∃ l1 l2, column (setSq b s none) (fileOf d) = l1 ++ c.opp :: l2 ∧
      column (setSq (setSq (setSq b s none) cap none) d (some ⟨c, .pawn⟩)) (fileOf d) =
        l1 ++ c :: l2 ∧
      ∀ g, g ≠ fileOf d → column (setSq (setSq (setSq b s none) cap none) d
        (some ⟨c, .pawn⟩)) g = column (setSq b s none) g := by
    rcases fwd_cases c with ⟨-, hw, -⟩ | ⟨-, hw, -⟩ <;> rw [hw] at hrd
    · obtain ⟨l1, l2, -, -, e1, e2, e3⟩ := column_adj (s := cap) (t := d) hcf.symm (by omega) hb
      rw [v3, v4] at e1
      rw [v1, v2] at e2
      rw [hfc] at e1 e2 e3
      exact ⟨l1, l2, e1, e2, e3⟩
    · obtain ⟨l1, l2, -, -, e1, e2, e3⟩ := column_adj (s := d) (t := cap) hcf (by omega)
        (fun u h1 h2 => hb u h2 h1)
      rw [v3, v4] at e1
      rw [v1, v2] at e2
      exact ⟨l1, l2, e1, e2, e3⟩
  obtain ⟨l1, l2, e1, e2, e3⟩ := key
  rw [column_setSq_ne _ _ _ hfne] at e1
  apply KCol.capture hf (c := c) _ _ _ hK
  · intro g h1 h2
    rw [e3 g h2, column_setSq_ne _ _ _ h1]
  · rw [e3 _ hfne.symm]
    exact dep_src hr hs
  · have hl1 := column_len hr (fileOf d)
    rw [e1, List.length_append, List.length_cons] at hl1
    rw [e1, e2]
    exact (loc_spec (by omega) c).2.2.1

/-- The pawn captured en passant stands beside the source square. -/
theorem ep_beside {p : Position} {m : Move} {cap : Sq} (hI : Inv p)
    (hp : pseudoLegal p m = true) (hs : p.board m.src = some ⟨p.turn, .pawn⟩)
    (hd : p.board m.dst = none)
    (h : shift m.src (1, fwd p.turn) = some m.dst ∨ shift m.src (-1, fwd p.turn) = some m.dst)
    (e : moveBoard p m = mv (setSq p.board cap none) m.src m.dst ⟨p.turn, .pawn⟩) :
    file cap = file m.dst ∧ rank cap = rank m.src := by
  have hfr : file m.src ≠ file m.dst ∧ (rank m.dst : Int) = rank m.src + fwd p.turn := by
    rcases h with h | h <;> rw [shift_eq] at h <;> simp only at h <;> omega
  have hep : p.ep = some m.dst := by
    unfold pseudoLegal at hp
    simp only [hs, Bool.and_eq_true, pawnOk, Bool.or_eq_true, beq_iff_eq] at hp
    obtain ⟨-, -, (⟨h1, -⟩ | ⟨⟨⟨-, h1⟩, -⟩, -⟩) | ⟨-, h2⟩⟩ := hp
    · rw [shift_eq] at h1; simp only at h1; omega
    · rw [shift_eq] at h1; simp only at h1; omega
    · rcases h2 with h2 | h2
      · rw [hd] at h2; cases h2
      · exact h2
  obtain ⟨-, home, land, side, a1, a2, a3, -, a5, -, -⟩ := hI.ep _ hep
  have hland : file land = file m.dst ∧ rank land = rank m.src := by
    rw [shift_eq] at a2 a3
    have hv := hfr.2
    cases ht : p.turn <;> rw [ht] at a1 a2 a3 hv <;>
      simp only [Color.opp, fwd, pawnRank] at * <;> omega
  have hmk : mkSq (file m.dst) (rank m.src) = some land := by rw [mkSq_eq]; omega
  have hz : moveBoard p m land = none := by
    unfold moveBoard
    simp [hs, hfr.1, hd, hmk, setSq_same]
  have hcl : land = cap := by
    apply Classical.byContradiction
    intro hne
    have h1 : land ≠ m.src := fun e => hfr.1 (by rw [← hland.1, e])
    have h2 : land ≠ m.dst := fun e => by rw [e, hd] at a5; cases a5
    rw [e, mv_ne _ _ h1 h2, setSq_ne _ _ hne, a5] at hz
    cases hz
  rw [← hcl]; exact hland

theorem kinv_step {p : Position} {m : Move} (hI : Inv p) (hI' : Inv (apply p m))
    (hl : legal p m = true) (hK : KInv p) : KInv (apply p m) := by
  unfold legal at hl
  rw [Bool.and_eq_true] at hl
  obtain ⟨hsh, hd⟩ := shape hI hl.1
  have hne := hsh.ne hd
  have hr := hI.board.pawnRanks
  have hr' : ∀ s c, moveBoard p m s = some ⟨c, .pawn⟩ → 1 ≤ rank s ∧ rank s ≤ 6 :=
    hI'.board.pawnRanks
  have hK : KB p.board := hK
  show KB (moveBoard p m)
  cases hsh with
  | plain k hk hs _ e => rw [e]; exact hK.piece hr hs hk hk hne
  | castle r t hs hd0 hr0 ht _ _ _ _ _ hrd htd e =>
    rw [e]
    have h1 := hK.piece (q' := ⟨p.turn, .king⟩) hr hs nofun nofun hne
    have hrs : r ≠ m.src := by rintro rfl; rw [hs] at hr0; cases hr0
    have hrt : r ≠ t := by rintro rfl; rw [hr0] at ht; cases ht
    refine h1.piece (q := ⟨p.turn, .rook⟩) (q' := ⟨p.turn, .rook⟩) ?_
      (by rw [mv_ne _ _ hrs hrd, hr0]) nofun nofun hrt
    intro s c h
    by_cases h1 : s = m.dst
    · rw [h1, mv_dst] at h; cases h
    · by_cases h2 : s = m.src
      · rw [h2, mv_src _ _ hne] at h; cases h
      · rw [mv_ne _ _ h2 h1] at h; exact hr s c h
  | push k hs hd0 h hk e =>
    rw [e]
    rcases hk with ⟨rfl, -⟩ | ⟨hp, hlast⟩
    · obtain ⟨n, hn, hK⟩ := hK
      exact ⟨n, by rw [mv_quiet_men hs hd0 hne]; exact hn, by rw [column_push hs hd0 h]; exact hK⟩
    · exact hK.promo hr hs hd0 h (promo_ne hp) hlast
  | double mid hs hd0 hm _ h1 h2 e =>
    rw [e]
    obtain ⟨n, hn, hK⟩ := hK
    refine ⟨n, by rw [mv_quiet_men hs hd0 hne]; exact hn, ?_⟩
    have hmd : mid ≠ m.dst := by
      rintro rfl
      rw [shift_eq] at h1 h2
      cases hc : p.turn <;> rw [hc] at h1 h2 <;> simp only [fwd] at h1 h2 <;> omega
    have h3 : shift mid (0, fwd p.turn) = some m.dst := by
      rw [shift_eq] at *
      simp only at *
      omega
    have f1 := column_push hs hm h1
    have f2 := column_push (b := mv p.board m.src mid ⟨p.turn, .pawn⟩) (mv_dst ..)
      (by rw [mv_ne _ _ hne.symm hmd.symm, hd0]) h3
    have e : mv (mv p.board m.src mid ⟨p.turn, .pawn⟩) mid m.dst ⟨p.turn, .pawn⟩ =
        mv p.board m.src m.dst ⟨p.turn, .pawn⟩ := by
      funext u
      simp only [mv, setSq]
      by_cases e1 : u = m.dst
      · simp [e1]
      · by_cases e2 : u = mid
        · subst e2; simp [e1, hm]
        · simp [e1, e2]
    rw [e, f1] at f2
    rw [f2]; exact hK
  | capture k k' hs hd0 h hk e =>
    rw [e] at hr' ⊢
    exact hK.pawnCapture hr hr' hs hd0 h hk
  | enPassant cap hs hd0 hc h _ e =>
    obtain ⟨h1, h2⟩ := ep_beside hI hl.1 hs hd0 h e
    rw [e]
    exact hK.enPassant hr hs hd0 hc h1 h2 h

theorem kinv_initial : KInv initial := by
  refine ⟨0, by decide +kernel, fun _ => .none, rfl, rfl, by decide +kernel⟩

/-- Every reachable position satisfies condition K. -/
theorem reachable_kinv {p : Position} (h : Reachable p) : KInv p := by
  induction h with
  | start => exact kinv_initial
  | step hp hl ih =>
    have hI := reachable_inv hp
    exact kinv_step hI (inv_step hI hl) hl ih

end Chess
