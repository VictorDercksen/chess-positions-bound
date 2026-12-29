import ChessSolve.Won.Region.RegMain

/-!
# Arrangements of a region, and moves along known paths
-/

namespace Chess.WonRegion
open Chess.Low

variable {P : Position → Prop} {T : Tm} {A : Abs} {c m : Nat}

/-- The same men on `W`, everything else unchanged. Nothing is said about moves. -/
structure Same (A : Abs) (W : List Sq) (b b1 : Board) : Prop where
  mem : Mem A b1
  off : ∀ s, s ∉ W → b1 s = b s
  cg : ∀ g l, l.Nodup → (∀ s, s ∈ W → s ∈ l) → cg b1 g l = cg b g l

theorem Same.refl {W : List Sq} {b : Board} (h : Mem A b) : Same A W b b :=
  ⟨h, fun _ _ => rfl, fun _ _ _ _ => rfl⟩

theorem Same.trans {W : List Sq} {b b1 b2 : Board} (h : Same A W b b1) (h' : Same A W b1 b2) :
    Same A W b b2 :=
  ⟨h'.mem, fun s hs => (h'.off s hs).trans (h.off s hs),
    fun g l h1 h2 => (h'.cg g l h1 h2).trans (h.cg g l h1 h2)⟩

theorem Same.swap {W : List Sq} (hW : ∀ s, s ∈ W → A s = FULL) {b : Board} (hb : Mem A b)
    {x y : Sq} (hx : x ∈ W) (hy : y ∈ W) (hs : swOK b x y) : Same A W b (sw b x y) := by
  refine ⟨?_, ?_, fun g l h3 h4 => cg_sw hs g h3 (h4 _ hx) (h4 _ hy)⟩
  · intro s
    rw [sw_tr]
    by_cases h3 : s = x
    · subst h3; rw [hW s hx, ← hW y hy]; simp only [tr, ite_true]; exact hb y
    · by_cases h4 : s = y
      · subst h4; rw [hW s hy, ← hW x hx]; simp only [tr, h3, ite_false, ite_true]; exact hb x
      · simp only [tr, h3, h4, ite_false]; exact hb s
  · intro s hs
    exact sw_off (fun e => hs (e ▸ hx)) (fun e => hs (e ▸ hy))

theorem men_sub (b : Board) {l l' : List Sq} (hl : l.Nodup) (h : ∀ s, s ∈ l → s ∈ l') :
    men b l ≤ men b l' := countP_sub _ hl h

theorem len_split {α : Type} {l : List α} (p : α → Bool) :
    l.length = (l.filter p).length + (l.filter fun s => !p s).length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.filter_cons, List.length_cons, ih]; cases p a <;> simp <;> omega

theorem len_cells (o : Nat) : (cells o).length = 16 := by simp [cells]

/-- An empty square, if there are fewer men than squares. -/
theorem exists_empty {b : Board} {l : List Sq} (h : men b l < l.length) : ∃ s, s ∈ l ∧ b s = none := by
  apply Classical.byContradiction
  intro h1
  have : men b l = l.length := by
    rw [men, List.countP_eq_length]
    intro s hs
    cases hbs : b s with
    | none => exact absurd ⟨s, hs, hbs⟩ h1
    | some _ => rfl
  omega

theorem men_exists {b : Board} {l : List Sq} (h : 0 < men b l) : ∃ s, s ∈ l ∧ (b s).isSome = true := by
  rw [men, List.countP_pos_iff] at h; exact h

theorem men_split (b : Board) (l F : List Sq) :
    men b l = men b (l.filter fun s => F.contains s) + men b (rest l F) := by
  rw [men_cg, men_cg, men_cg]; exact cg_rest b gMan l F

theorem filter_perm {v W : List Sq} (hv : v.Nodup) (hW : W.Nodup) (h : ∀ s, s ∈ v → s ∈ W) :
    (W.filter fun s => v.contains s).Perm v := by
  have h1 : (W.filter fun s => v.contains s).Nodup := List.Pairwise.filter _ hW
  rw [List.perm_ext_iff_of_nodup h1 hv]
  intro s
  simp only [List.mem_filter, List.contains_eq_mem, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun hs => ⟨h s hs, hs⟩⟩

/-- There is an arrangement with fewer than `c` men in a given window. -/
theorem thin (hcm : c = m + 3) {W : List Sq} (hWn : W.Nodup) (hW : ∀ s, s ∈ W → A s = FULL)
    {v : Nat} (hv : Wd W v) : ∀ (k : Nat) (b : Board), Mem A b → (∀ e, bis b e W ≤ m) →
      men b W + 17 ≤ W.length + c → men b (cells v) + 1 ≤ c + k →
      ∃ b1, Same A W b b1 ∧ men b1 (cells v) + 1 ≤ c
  | 0, b, hb, _, _, h => ⟨b, Same.refl hb, h⟩
  | k + 1, b, hb, h1, h2, h3 => by
    by_cases h4 : men b (cells v) + 1 ≤ c
    · exact ⟨b, Same.refl hb, h4⟩
    have hvn := nodup_cells hv.org
    have hp := filter_perm hvn hWn hv.sub
    have e1 := men_split b W (cells v)
    have e2 : men b (W.filter fun s => (cells v).contains s) = men b (cells v) := hp.countP_eq _
    have e3 : (rest W (cells v)).length + 16 = W.length := by
      have h5 := len_split (l := W) fun s => (cells v).contains s
      have h6 := hp.length_eq
      rw [len_cells] at h6
      rw [rest, h5, h6]; omega
    obtain ⟨e, he, hbe⟩ := exists_empty (b := b) (l := rest W (cells v)) (by omega)
    obtain ⟨heW, hev⟩ := mem_rest.mp he
    have h5 : ∃ q, q ∈ cells v ∧ (b q).isSome = true ∧ (isB (b q) = false ∨ dk q = dk e) := by
      apply Classical.byContradiction
      intro h5
      have : men b (cells v) ≤ bis b (!dk e) W := by
        refine Nat.le_trans ?_ (countP_sub _ hvn hv.sub)
        refine List.countP_mono_left fun q hq hbq => ?_
        have h6 : isB (b q) = true := by
          cases hx : isB (b q) with
          | true => rfl
          | false => exact absurd ⟨q, hq, hbq, .inl hx⟩ h5
        have h7 : dk q ≠ dk e := fun h => h5 ⟨q, hq, hbq, .inr h⟩
        rw [h6]
        revert h7; cases dk q <;> cases dk e <;> simp
      have := h1 (!dk e)
      omega
    obtain ⟨q, hq, hbq, h6⟩ := h5
    have hsw : swOK b q e := by
      rcases h6 with h6 | h6
      · exact .inr ⟨h6, by rw [hbe]; rfl⟩
      · exact .inl h6
    have r := Same.swap hW hb (hv.sub q hq) heW hsw
    have hWW : ∀ s, s ∈ W → s ∈ W := fun _ h => h
    have h7 : men b (cells v) = men (sw b q e) (cells v) + 1 := by
      refine countP_new hvn hq ?_ hbq ?_
      · rw [sw_left, hbe]; rfl
      · intro t ht htq
        rw [sw_off htq]
        rintro rfl; exact hev ht
    obtain ⟨b1, r1, h8⟩ := thin hcm hWn hW hv k (sw b q e) r.mem
      (fun e => by rw [bis_cg, r.cg _ _ hWn hWW, ← bis_cg]; exact h1 e)
      (by rw [men_cg, r.cg _ _ hWn hWW, ← men_cg]; exact h2) (by omega)
    exact ⟨b1, r.trans r1, h8⟩

theorem col_cells {o : Nat} (ho : org o) (e : Bool) :
    (cells o).countP (fun s => dk s == e) = 8 := by
  have : ∀ o ∈ (List.range 40).filter (fun o => o % 8 ≤ 4), ∀ e ∈ [true, false],
      (cells o).countP (fun s => dk s == e) = 8 := by decide +kernel
  exact this o (org_mem ho) e (by cases e <;> simp)

/-- The squares `Z` of a window with at most six men can be made empty, if `Z` has at most two
squares of each colour. -/
theorem clear {W : List Sq} (hW : ∀ s, s ∈ W → A s = FULL) {v : Nat} (hv : Wd W v) {Z : List Sq}
    (hZ : Z.Nodup) (hZv : ∀ s, s ∈ Z → s ∈ cells v) (hZ2 : ∀ e, Z.countP (fun s => dk s == e) ≤ 2) :
    ∀ (k : Nat) (b : Board), Mem A b → men b (cells v) ≤ 6 → men b Z ≤ k →
      ∃ b1, Same A W b b1 ∧ men b1 (cells v) = men b (cells v) ∧ ∀ s, s ∈ Z → b1 s = none
  | 0, b, hb, _, h => by
    refine ⟨b, Same.refl hb, rfl, fun s hs => ?_⟩
    have h : men b Z = 0 := by omega
    rw [men, List.countP_eq_zero] at h
    have := h s hs
    cases hx : b s with
    | none => rfl
    | some _ => rw [hx] at this; simp at this
  | k + 1, b, hb, h1, h2 => by
    by_cases h0 : men b Z = 0
    · exact clear hW hv hZ hZv hZ2 0 b hb h1 (by omega) |>.imp fun _ h => h
    obtain ⟨z, hz, hbz⟩ := men_exists (by omega : 0 < men b Z)
    have hvn := nodup_cells hv.org
    have h3 : ∃ e, e ∈ cells v ∧ e ∉ Z ∧ dk e = dk z ∧ b e = none := by
      apply Classical.byContradiction
      intro h3
      -- all squares of this colour outside `Z` hold men
      let l := (cells v).filter fun s => dk s == dk z
      have hl : l.length = 8 := by
        have := col_cells hv.org (dk z)
        rwa [List.countP_eq_length_filter] at this
      have hln : l.Nodup := List.Pairwise.filter _ hvn
      have h4 := len_split (l := l) fun s => Z.contains s
      have h5 : (l.filter fun s => Z.contains s).length ≤ 2 := by
        refine Nat.le_trans ?_ (hZ2 (dk z))
        rw [List.countP_eq_length_filter]
        apply List.Nodup.length_le_of_subset (List.Pairwise.filter _ hln)
        intro s hs
        simp only [l, List.mem_filter, List.contains_eq_mem, decide_eq_true_eq] at hs ⊢
        exact ⟨hs.2, hs.1.2⟩
      have h6 : men b (z :: l.filter fun s => !Z.contains s) ≤ men b (cells v) := by
        apply men_sub
        · rw [List.nodup_cons]
          exact ⟨by simp [hz], List.Pairwise.filter _ hln⟩
        · intro s hs
          rcases List.mem_cons.mp hs with rfl | hs
          · exact hZv _ hz
          · exact (List.mem_filter.mp (List.mem_filter.mp hs).1).1
      have h7 : men b (z :: l.filter fun s => !Z.contains s) =
          (z :: l.filter fun s => !Z.contains s).length := by
        rw [men, List.countP_eq_length]
        intro s hs
        rcases List.mem_cons.mp hs with rfl | hs
        · exact hbz
        · cases hx : b s with
          | some _ => rfl
          | none =>
            simp only [l, List.mem_filter, List.contains_eq_mem, Bool.not_eq_true',
              decide_eq_false_iff_not, beq_iff_eq] at hs
            exact absurd ⟨s, hs.1.1, hs.2, hs.1.2, hx⟩ h3
      rw [h7, List.length_cons] at h6
      omega
    obtain ⟨e, he, heZ, hd, hbe⟩ := h3
    have hzv := hZv z hz
    have r := Same.swap hW hb (hv.sub z hzv) (hv.sub e he) (.inl hd.symm)
    have h7 : men b Z = men (sw b z e) Z + 1 := by
      refine countP_new hZ hz ?_ hbz ?_
      · rw [sw_left, hbe]; rfl
      · intro t ht htz
        rw [sw_off htz]
        rintro rfl; exact heZ ht
    have h8 : men (sw b z e) (cells v) = men b (cells v) := by
      rw [men_cg, men_cg]; exact cg_sw (.inl hd.symm) _ hvn hzv he
    obtain ⟨b1, r1, h9, h10⟩ := clear hW hv hZ hZv hZ2 k (sw b z e) r.mem (by omega) (by omega)
    exact ⟨b1, r.trans r1, h9.trans h8, h10⟩

/-- A region with room: the number of men is not too large for the arguments above. -/
structure Room (A : Abs) (c m : Nat) (ns : List Node) (b : Board) : Prop where
  mem : Mem A b
  bis : ∀ e, bis b e (reg ns) ≤ m
  num : men b (reg ns) + 17 ≤ (reg ns).length + c
  sp : ∃ o, o ∈ wins ns ∧ men b (cells o) ≤ c

theorem Room.conn (E : Env P T A c m) {ns : List Node} (hN : okN ns = true)
    (hA : ∀ s, s ∈ reg ns → A s = FULL) {b b1 : Board} (h : Room A c m ns b)
    (r : Same A (reg ns) b b1) (hs : ∃ o, o ∈ wins ns ∧ men b1 (cells o) ≤ c) : Cn P T b b1 := by
  have hn := (okN_tree hN).nodup
  refine region E hN hA ⟨⟨h.mem, h.bis, by simp⟩, ⟨r.mem, ?_, by simp⟩, h.sp, hs, by simp,
    fun s hs => (r.off s hs).symm, fun g => (r.cg g _ hn fun _ h => h).symm⟩
  intro e
  rw [bis_cg, r.cg _ _ hn fun _ h => h, ← bis_cg]; exact h.bis e

/-- Empty squares in a window. -/
theorem tidy (E : Env P T A c m) (hc7 : c ≤ 7) {ns : List Node} (hN : okN ns = true)
    (hA : ∀ s, s ∈ reg ns → A s = FULL) {b : Board} (h : Room A c m ns b) {v : Nat}
    (hv : v ∈ wins ns) {Z : List Sq} (hZ : Z.Nodup) (hZv : ∀ s, s ∈ Z → s ∈ cells v)
    (hZ2 : ∀ e, Z.countP (fun s => dk s == e) ≤ 2) :
    ∃ b1, Cn P T b b1 ∧ Same A (reg ns) b b1 ∧ men b1 (cells v) + 1 ≤ c ∧
      ∀ s, s ∈ Z → b1 s = none := by
  have hT := okN_tree hN
  have hW := hT.wd v hv
  obtain ⟨b1, r1, h1⟩ := thin E.hm hT.nodup hA hW (men b (cells v)) b h.mem h.bis h.num (by have := E.hm; omega)
  obtain ⟨b2, r2, h2, h3⟩ := clear hA hW hZ hZv hZ2 (men b1 Z) b1 r1.mem (by omega) (Nat.le_refl _)
  have r := r1.trans r2
  exact ⟨b2, h.conn E hN hA r ⟨v, hv, by omega⟩, r, by omega, h3⟩

/-- A chosen man on a chosen square, and empty squares in the same window. -/
theorem setup (E : Env P T A c m) (hc7 : c ≤ 7) {ns : List Node} (hN : okN ns = true)
    (hA : ∀ s, s ∈ reg ns → A s = FULL) {b : Board} (h : Room A c m ns b) {v : Nat}
    (hv : v ∈ wins ns) {y : Sq} {Z : List Sq} (hZ : (y :: Z).Nodup)
    (hZv : ∀ s, s ∈ y :: Z → s ∈ cells v)
    (hZ2 : ∀ e, (y :: Z).countP (fun s => dk s == e) ≤ 2) {q : Sq} (hq : q ∈ reg ns)
    (hbq : (b q).isSome = true) (hd : isB (b q) = true → dk q = dk y) :
    ∃ b1, Cn P T b b1 ∧ Same A (reg ns) b b1 ∧ men b1 (cells v) ≤ c ∧ b1 y = b q ∧
      ∀ s, s ∈ Z → b1 s = none := by
  have hT := okN_tree hN
  have hW := hT.wd v hv
  obtain ⟨b1, -, r1, h1, h2⟩ := tidy E hc7 hN hA h hv hZ hZv hZ2
  obtain ⟨q', hq', he⟩ := find_same (fun g => (r1.cg g _ hT.nodup fun _ h => h).symm) hq
  obtain ⟨k1, k2, k3⟩ := ccod_isB he
  have hyv := hZv y (by simp)
  have hby := h2 y (by simp)
  have hsw : swOK b1 y q' := by
    cases hx : isB (b q) with
    | true => exact .inl ((k2 (k1.trans hx)).trans (hd hx)).symm
    | false => exact .inr ⟨by rw [hby]; rfl, k1.trans hx⟩
  have r2 := Same.swap hA r1.mem (hW.sub y hyv) hq' hsw
  have r := r1.trans r2
  have h3 : men (sw b1 y q') (cells v) ≤ men b1 (cells v) + 1 := by
    have : men (sw b1 y q') (cells v) ≤ (cells v).countP (fun s => (b1 s).isSome) + 1 := by
      refine countP_but_one (q := y) (nodup_cells hW.org) fun t ht hty hbt => ?_
      by_cases h4 : t = q'
      · subst h4; exact k3.trans hbq
      · rw [sw_off hty h4] at hbt; exact hbt
    exact this
  refine ⟨sw b1 y q', h.conn E hN hA r ⟨v, hv, by omega⟩, r, by omega, ?_, fun s hs => ?_⟩
  · rw [sw_left]; exact ccod_eq he
  · have h5 := h2 s (by simp [hs])
    have h6 : s ≠ y := by rintro rfl; simp [hs] at hZ
    have h7 : s ≠ q' := by
      rintro rfl
      have := k3.trans hbq
      rw [h5] at this; cases this
    rw [sw_off h6 h7, h5]

/-! ## Known paths -/

/-- Empty squares that are known, without the two ends of a move. -/
def emp (T : Tm) (A : Abs) (x y : Sq) : Board := fun s =>
  if A s == 1 && !T.sq s && s != x && s != y then none else some ⟨.white, .pawn⟩

/-- The man `p` can go from `x` over the squares of the list; `A` is the board without him. -/
def goB (T : Tm) (A : Abs) (p : Piece) : Sq → List Sq → Bool
  | _, [] => true
  | x, y :: l => A y == 1 && !T.sq y && safeT T (aset A y (2 ^ cod (some p))) &&
      geo (emp T A x y) p.color p.kind x y none && geo (emp T A x y) p.color p.kind y x none &&
      goB T A p y l

def lastD (x : Sq) : List Sq → Sq
  | [] => x
  | y :: l => lastD y l

theorem setSq_mem {A : Abs} {b : Board} (h : Mem A b) {s : Sq} : Mem (aset A s 1) (setSq b s none) :=
  h.set (by decide)

theorem goB_sound (hP : QC P) (hT : T.ok = true) {p : Piece} : ∀ {l : List Sq} {x : Sq} {b : Board},
    b x = some p → Mem A (setSq b x none) → KS T b → Free T b → T.sq x = false → A x = 1 →
    goB T A p x l = true → Cn P T b (mv b x (lastD x l) p)
  | [], x, b, hx, _, _, _, _, _, _ => by
    have : mv b x (lastD x []) p = b := by
      funext s; simp only [mv, setSq, lastD]; split
      · subst_vars; exact hx.symm
      · rfl
    rw [this]; exact Cn.rfl
  | y :: l, x, b, hx, hm, hk, hf, htx, hAx, h => by
    simp only [goB, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
    by_cases hxy : x = y
    · subst hxy
      show Cn P T b (mv b x (lastD x l) p)
      exact goB_sound hP hT hx hm hk hf htx hAx h6
    have hy : b y = none := by
      have := hm.none h1
      simpa [setSq, Ne.symm hxy] using this
    have hm1 : Mem (aset A y (2 ^ cod (some p))) (mv b x y p) :=
      hm.set (by simp [Nat.testBit_two_pow_self])
    have s1 : Cn P T b (mv b x y p) := by
      refine Cn.move (f := emp T A x y) hP hT hf hk (safeT_ks h3 hm1) hx hy h2 ?_ h4 h5
      intro s hs
      simp only [emp] at hs
      split at hs
      · rename_i h7
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', bne_iff_ne] at h7
        have := hm.none h7.1.1.1
        simp only [setSq, h7.1.2, ite_false] at this
        exact ⟨this, h7.1.1.2, h7.2⟩
      · cases hs
    have e0 : setSq (mv b x y p) y none = setSq b x none := by
      funext s
      simp only [mv, setSq]
      by_cases h7 : s = y
      · subst h7; simp [hy]
      · simp [h7]
    have e1 : mv (mv b x y p) y (lastD y l) p = mv b x (lastD y l) p := by
      simp only [mv] at e0 ⊢; rw [e0]
    have s2 := goB_sound (l := l) (x := y) (b := mv b x y p) hP hT (by simp [mv, setSq])
      (by rw [e0]; exact hm) (safeT_ks h3 hm1) (safeT_free h3 hm1) h2 h1 h6
    rw [e1] at s2
    exact s1.trans s2

end Chess.WonRegion
