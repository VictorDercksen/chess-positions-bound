import ChessBound.WalMain
import ChessBound.RegTidy

/-! # Empty squares in a window with a wall -/

namespace Chess.RegW
open Chess.Low Chess.Reg

variable {wl : Sq → Bool} {P : Position → Prop} {T : Tm} {A : Abs} {c m : Nat}

theorem zo_len (wl : Sq → Bool) (o : Nat) : (zo wl o).length = ((cells o).filter wl).length := by
  rw [zo, cells, List.filter_map, List.length_map]; rfl

theorem len_cw (wl : Sq → Bool) (o : Nat) : (cw wl o).length + (zo wl o).length = 16 := by
  have := len_split (l := cells o) wl
  rw [zo_len, cw]; rw [len_cells] at this; omega

theorem col_cw {o : Nat} (ho : Og wl o) (e : Bool) :
    8 ≤ (cw wl o).countP (fun s => dk s == e) + (zo wl o).length := by
  have h1 : ∀ o ∈ (List.range 40).filter (fun o => o % 8 ≤ 4), ∀ e ∈ [true, false],
      (cells o).countP (fun s => dk s == e) = 8 := by decide +kernel
  have h2 := h1 o (org_mem ho.org) e (by cases e <;> simp)
  have h3 : ∀ l : List Sq, l.countP (fun s => dk s == e) ≤
      (l.filter fun s => !wl s).countP (fun s => dk s == e) + (l.filter wl).length := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.countP_cons, List.filter_cons]
      cases wl a <;> simp [List.countP_cons] <;> split <;> omega
  have := h3 (cells o)
  rw [zo_len, cw]; omega

/-- There is an arrangement with fewer than `c` men in a given window. -/
theorem thin (hcm : c = m + 4) {W : List Sq} (hWn : W.Nodup) (hW : ∀ s, s ∈ W → A s = FULL)
    {v : Nat} (hv : Wd wl W v) : ∀ (k : Nat) (b : Board), Mem A b → (∀ e, bis b e W ≤ m) →
      men b W + 17 ≤ W.length + c → men b (cw wl v) + 1 ≤ cap wl c v + k →
      ∃ b1, Same A W b b1 ∧ men b1 (cw wl v) + 1 ≤ cap wl c v
  | 0, b, hb, _, _, h => ⟨b, Same.refl hb, h⟩
  | k + 1, b, hb, h1, h2, h3 => by
    by_cases h4 : men b (cw wl v) + 1 ≤ cap wl c v
    · exact ⟨b, Same.refl hb, h4⟩
    have hcp := hv.org.cap (c := c) (by omega)
    have hlen := len_cw wl v
    have hvn := nodup_cw hv.org
    have hp := filter_perm hvn hWn hv.sub
    have e1 := men_split b W (cw wl v)
    have e2 : men b (W.filter fun s => (cw wl v).contains s) = men b (cw wl v) := hp.countP_eq _
    have e3 : (rest W (cw wl v)).length + (cw wl v).length = W.length := by
      have h5 := len_split (l := W) fun s => (cw wl v).contains s
      have h6 := hp.length_eq
      rw [rest, h5, h6]; omega
    obtain ⟨e, he, hbe⟩ := exists_empty (b := b) (l := rest W (cw wl v)) (by omega)
    obtain ⟨heW, hev⟩ := mem_rest.mp he
    have h5 : ∃ q, q ∈ cw wl v ∧ (b q).isSome = true ∧ (isB (b q) = false ∨ dk q = dk e) := by
      apply Classical.byContradiction
      intro h5
      have : men b (cw wl v) ≤ bis b (!dk e) W := by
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
    have h7 : men b (cw wl v) = men (sw b q e) (cw wl v) + 1 := by
      refine countP_new hvn hq ?_ hbq ?_
      · rw [sw_left, hbe]; rfl
      · intro t ht htq
        rw [sw_off htq]
        rintro rfl; exact hev ht
    obtain ⟨b1, r1, h8⟩ := thin hcm hWn hW hv k (sw b q e) r.mem
      (fun e => by rw [bis_cg, r.cg _ _ hWn hWW, ← bis_cg]; exact h1 e)
      (by rw [men_cg, r.cg _ _ hWn hWW, ← men_cg]; exact h2) (by omega)
    exact ⟨b1, r.trans r1, h8⟩

/-- The squares `Z` of a window with at most six men can be made empty, if `Z` has at most two
squares of each colour. -/
theorem clear {W : List Sq} (hW : ∀ s, s ∈ W → A s = FULL) {v : Nat} (hv : Wd wl W v) {Z : List Sq}
    (hZ : Z.Nodup) (hZv : ∀ s, s ∈ Z → s ∈ cw wl v) (hZ2 : ∀ e, Z.countP (fun s => dk s == e) ≤ 2) :
    ∀ (k : Nat) (b : Board), Mem A b → men b (cw wl v) + (zo wl v).length ≤ 6 → men b Z ≤ k →
      ∃ b1, Same A W b b1 ∧ men b1 (cw wl v) = men b (cw wl v) ∧ ∀ s, s ∈ Z → b1 s = none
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
    have hvn := nodup_cw hv.org
    have h3 : ∃ e, e ∈ cw wl v ∧ e ∉ Z ∧ dk e = dk z ∧ b e = none := by
      apply Classical.byContradiction
      intro h3
      -- all squares of this colour outside `Z` hold men
      let l := (cw wl v).filter fun s => dk s == dk z
      have hl : 8 ≤ l.length + (zo wl v).length := by
        have := col_cw hv.org (dk z)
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
      have h6 : men b (z :: l.filter fun s => !Z.contains s) ≤ men b (cw wl v) := by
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
    have h8 : men (sw b z e) (cw wl v) = men b (cw wl v) := by
      rw [men_cg, men_cg]; exact cg_sw (.inl hd.symm) _ hvn hzv he
    obtain ⟨b1, r1, h9, h10⟩ := clear hW hv hZ hZv hZ2 k (sw b z e) r.mem (by omega) (by omega)
    exact ⟨b1, r.trans r1, h9.trans h8, h10⟩

/-- A region with room: the number of men is not too large for the arguments above. -/
structure Room (wl : Sq → Bool) (A : Abs) (c m : Nat) (ns : List Node) (b : Board) : Prop where
  mem : Mem A b
  bis : ∀ e, bis b e (reg ns) ≤ m
  num : men b (reg ns) + 17 ≤ (reg ns).length + c
  sp : ∃ o, o ∈ wins ns ∧ men b (cw wl o) ≤ cap wl c o

theorem Room.conn (E : Env wl P T A c m) {ns : List Node} (hN : okN wl ns = true)
    (hA : ∀ s, s ∈ reg ns → A s = FULL) {b b1 : Board} (h : Room wl A c m ns b)
    (r : Same A (reg ns) b b1) (hs : ∃ o, o ∈ wins ns ∧ men b1 (cw wl o) ≤ cap wl c o) : Cn P T b b1 := by
  have hn := (okN_tree hN).nodup
  refine region E hN hA ⟨⟨h.mem, h.bis, by simp⟩, ⟨r.mem, ?_, by simp⟩, h.sp, hs, by simp,
    fun s hs => (r.off s hs).symm, fun g => (r.cg g _ hn fun _ h => h).symm⟩
  intro e
  rw [bis_cg, r.cg _ _ hn fun _ h => h, ← bis_cg]; exact h.bis e

/-- Empty squares in a window. -/
theorem tidy (E : Env wl P T A c m) (hc7 : c ≤ 7) {ns : List Node} (hN : okN wl ns = true)
    (hA : ∀ s, s ∈ reg ns → A s = FULL) {b : Board} (h : Room wl A c m ns b) {v : Nat}
    (hv : v ∈ wins ns) {Z : List Sq} (hZ : Z.Nodup) (hZv : ∀ s, s ∈ Z → s ∈ cw wl v)
    (hZ2 : ∀ e, Z.countP (fun s => dk s == e) ≤ 2) :
    ∃ b1, Cn P T b b1 ∧ Same A (reg ns) b b1 ∧ men b1 (cw wl v) + 1 ≤ cap wl c v ∧
      ∀ s, s ∈ Z → b1 s = none := by
  have hT := okN_tree hN
  have hW := hT.wd v hv
  have hcp := hW.org.cap E.c1
  obtain ⟨b1, r1, h1⟩ := thin E.hm hT.nodup hA hW (men b (cw wl v)) b h.mem h.bis h.num (by have := E.hm; omega)
  obtain ⟨b2, r2, h2, h3⟩ := clear hA hW hZ hZv hZ2 (men b1 Z) b1 r1.mem (by omega) (Nat.le_refl _)
  have r := r1.trans r2
  exact ⟨b2, h.conn E hN hA r ⟨v, hv, by omega⟩, r, by omega, h3⟩

/-- A chosen man on a chosen square, and empty squares in the same window. -/
theorem setup (E : Env wl P T A c m) (hc7 : c ≤ 7) {ns : List Node} (hN : okN wl ns = true)
    (hA : ∀ s, s ∈ reg ns → A s = FULL) {b : Board} (h : Room wl A c m ns b) {v : Nat}
    (hv : v ∈ wins ns) {y : Sq} {Z : List Sq} (hZ : (y :: Z).Nodup)
    (hZv : ∀ s, s ∈ y :: Z → s ∈ cw wl v)
    (hZ2 : ∀ e, (y :: Z).countP (fun s => dk s == e) ≤ 2) {q : Sq} (hq : q ∈ reg ns)
    (hbq : (b q).isSome = true) (hd : isB (b q) = true → dk q = dk y) :
    ∃ b1, Cn P T b b1 ∧ Same A (reg ns) b b1 ∧ men b1 (cw wl v) ≤ cap wl c v ∧ b1 y = b q ∧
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
  have h3 : men (sw b1 y q') (cw wl v) ≤ men b1 (cw wl v) + 1 := by
    have : men (sw b1 y q') (cw wl v) ≤ (cw wl v).countP (fun s => (b1 s).isSome) + 1 := by
      refine countP_but_one (q := y) (nodup_cw hW.org) fun t ht hty hbt => ?_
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


end Chess.RegW
