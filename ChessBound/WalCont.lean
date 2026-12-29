import ChessBound.WalWin

/-! # From the checks to contents of a window with a wall -/

namespace Chess.RegW
open Chess.Reg

def seedW (zs fr : List Nat) (e : Entry) : List (List Nat) :=
  if e.2.1.isEmpty then [e.2.2.map (2 ^ ·)]
  else e.2.1.map fun q => masks fr (avo (zs ++ (q.2 :: e.1)))

noncomputable def chkW (zs fr : List Nat) (k : Nat) (e : Entry) : Bool := chk fr (avo (zs ++ e.1)) (seedW zs fr e) k

/-- The cells are different, fit the types and are no walls. -/
def satW (zs ts ps : List Nat) : Bool := satB ts ps && ps.all fun x => !zs.contains x

theorem satW_iff {zs ts ps : List Nat} : satW zs ts ps = true ↔ (ps.length = ts.length ∧
    ∀ i, i < ts.length → ps.getD i 0 < 16 ∧ (dom (ts.getD i 0)).testBit (ps.getD i 0) = true ∧
      ∀ j, j < i → ps.getD j 0 ≠ ps.getD i 0) ∧ ∀ x, x ∈ ps → x ∉ zs := by
  rw [satW, Bool.and_eq_true, satB_iff, List.all_eq_true]
  simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]

def ordW (zs sl fr : List Nat) : List Entry → Bool
  | [] => false
  | [e] => e.2.1.isEmpty && satW zs (sl ++ fr) (e.1 ++ e.2.2) && e.1.length == sl.length
  | e :: es => !e.2.1.isEmpty && ordW zs sl fr es && satW zs sl e.1 && e.2.1.all fun q =>
      decide (q.1 < sl.length) && (es.map (·.1)).contains (e.1.set q.1 q.2) &&
      decide (q.2 < 16) && stp (sl.getD q.1 0) q.2 (e.1.getD q.1 0)

def covW.go (zs : List Nat) (D : List (List Nat)) : List Nat → List Nat → Bool
  | [], ps => D.contains ps
  | t :: ts, ps => (List.range 16).all fun a =>
      !(dom t).testBit a || ps.contains a || zs.contains a || covW.go zs D ts (ps ++ [a])

/-- All choices of the fixed cells occur. -/
def covW (zs ts ps : List Nat) (D : List (List Nat)) : Bool := covW.go zs D ts ps

/-- A placement of all men, put together from fixed and free men. -/
theorem sat_catW {zs sl fr ps : List Nat} (hp : satW zs sl ps = true) {p : Nat → Nat}
    (h : Sat (masks fr (avo (zs ++ ps))) p) : Sat (masks (sl ++ fr) (avo zs)) (cat ps p) := by
  obtain ⟨⟨hl, hp⟩, hz⟩ := satW_iff.mp hp
  rw [Sat_iff] at h ⊢
  intro i hi
  rw [List.length_append] at hi
  rw [getD_append]
  by_cases h1 : i < sl.length
  · have h2 := hp i h1
    have h1' : i < ps.length := by omega
    simp only [cat, h1, h1', ite_true]
    refine ⟨h2.2.1, by
      have h7 : ps.getD i 0 ∈ ps := by rw [getD_eq h1']; exact List.getElem_mem h1'
      rw [avo_bit h2.1, List.contains_eq_mem, decide_eq_false (hz _ h7)]; rfl, fun j hj => ?_⟩
    have hj' : j < ps.length := by omega
    simp only [hj', ite_true]; exact h2.2.2 j hj
  · have h1' : ¬ i < ps.length := by omega
    have h2 := h (i - ps.length) (by omega)
    have h16 : p (i - ps.length) < 16 := bit_lt (dom_lt _) h2.1
    simp only [cat, h1, h1', ite_false]
    refine ⟨by rw [← hl]; exact h2.1, ?_, fun j hj => ?_⟩
    · have h3 := h2.2.1
      rw [avo_bit h16] at h3 ⊢
      simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not, List.mem_append, not_or] at h3 ⊢
      exact h3.1
    split
    · rename_i hj'
      intro e
      have h3 := h2.2.1
      rw [avo_bit h16, ← e, Bool.not_eq_true'] at h3
      have : ps.getD j 0 ∈ ps := by rw [getD_eq hj']; exact List.getElem_mem hj'
      rw [List.contains_eq_mem, decide_eq_false_iff_not] at h3
      exact h3 (List.mem_append.mpr (.inr this))
    · exact h2.2.2 _ (by omega)

theorem cont_ofW {zs sl fr : List Nat} {es : List Entry} (ho : ordW zs sl fr es = true)
    (hr : ∀ e, e ∈ es → ∃ k, chkW zs fr k e = true) (hc : covW zs sl [] (es.map (·.1)) = true) :
    ContW zs (sl ++ fr) := by
  -- the first placement
  obtain ⟨e0, h0, h1⟩ : ∃ e0 : Entry, satW zs (sl ++ fr) (e0.1 ++ e0.2.2) = true ∧
      (∀ I : (Nat → Nat) → Prop,
        (∀ p q, (∀ i, i < (sl ++ fr).length → p i = q i) → I p → I q) →
        (∀ p i a, i < (sl ++ fr).length → Sat (masks (sl ++ fr) (avo zs)) p →
          Sat (masks (sl ++ fr) (avo zs)) (upd p i a) →
          stp ((sl ++ fr).getD i 0) (p i) a = true → I p → I (upd p i a)) →
        I (fun i => (e0.1 ++ e0.2.2).getD i 0) →
        ∀ e, e ∈ es → satW zs sl e.1 = true ∧
          ∀ p, Sat (masks fr (avo (zs ++ e.1))) p → I (cat e.1 p)) := by
    clear hc
    -- one check
    have one : ∀ I : (Nat → Nat) → Prop,
        (∀ p q, (∀ i, i < (sl ++ fr).length → p i = q i) → I p → I q) →
        (∀ p i a, i < (sl ++ fr).length → Sat (masks (sl ++ fr) (avo zs)) p →
          Sat (masks (sl ++ fr) (avo zs)) (upd p i a) →
          stp ((sl ++ fr).getD i 0) (p i) a = true → I p → I (upd p i a)) →
        ∀ e : Entry, satW zs sl e.1 = true → (∃ k, chkW zs fr k e = true) →
        (∀ ms, ms ∈ seedW zs fr e → ∀ p, Sat (masks fr (avo (zs ++ e.1))) p → Sat ms p → I (cat e.1 p)) →
        ∀ p, Sat (masks fr (avo (zs ++ e.1))) p → I (cat e.1 p) := by
      rintro I ext step e he ⟨k, hk⟩ hs
      have hl : e.1.length = sl.length := (satW_iff.mp he).1.1
      refine chk_sound hk (fun p => I (cat e.1 p)) ?_ hs ?_
      · intro p q h
        apply ext
        intro i hi
        rw [List.length_append] at hi
        simp only [cat]; split
        · rfl
        · exact h _ (by omega)
      · intro p i a hi h1 h2 h3 h4
        rw [cat_upd]
        refine step _ _ _ (by rw [List.length_append]; omega) (sat_catW he h1) ?_ ?_ h4
        · rw [← cat_upd]; exact sat_catW he h2
        · rw [getD_append, hl]
          have : ¬ i + sl.length < sl.length := by omega
          simp only [this, ite_false, cat, hl, Nat.add_sub_cancel]
          exact h3
    induction es with
    | nil => cases ho
    | cons e es ih =>
      cases es with
      | nil =>
        simp only [ordW, Bool.and_eq_true, beq_iff_eq] at ho
        obtain ⟨⟨h1, h2⟩, h3⟩ := ho
        refine ⟨e, h2, fun I ext step hI e' he' => ?_⟩
        simp only [List.mem_singleton] at he'
        subst he'
        obtain ⟨⟨g1, g2⟩, g3⟩ := satW_iff.mp h2
        rw [List.length_append, List.length_append] at g1
        have hs : satW zs sl e'.1 = true := by
          rw [satW_iff]
          refine ⟨⟨h3, fun i hi => ?_⟩, fun x hx => g3 x (List.mem_append.mpr (.inl hx))⟩
          have := g2 i (by rw [List.length_append]; omega)
          simp only [getD_append, hi, h3, ite_true] at this
          refine ⟨this.1, this.2.1, fun j hj => ?_⟩
          have h5 := this.2.2 j hj
          have h6 : j < sl.length := by omega
          simpa [h6] using h5
        refine ⟨hs, one I ext step e' hs (hr e' (by simp)) ?_⟩
        intro ms hms p _ hp
        simp only [seedW, h1, ite_true, List.mem_singleton] at hms
        subst hms
        refine ext _ _ (fun i hi => ?_) hI
        rw [getD_append]
        simp only [cat]
        split
        · rfl
        · have hi' : i - e'.1.length < e'.2.2.length := by rw [List.length_append] at hi; omega
          have := (hp (i - e'.1.length) (by simpa using hi')).1
          rw [getD_eq (by simpa using hi'), List.getElem_map, Nat.testBit_two_pow] at this
          rw [getD_eq hi']
          simpa using this
      | cons e1 es =>
        rw [ordW] at ho
        · simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at ho
          obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := ho
          obtain ⟨e0, h5, h6⟩ := ih h2 fun e he => hr e (by simp [he])
          refine ⟨e0, h5, fun I ext step hI => ?_⟩
          have h7 := h6 I ext step hI
          intro e' he'
          rcases List.mem_cons.mp he' with rfl | he'
          · refine ⟨h3, one I ext step e' h3 (hr e' (by simp)) ?_⟩
            intro ms hms p hp hp'
            simp only [seedW, h1, Bool.false_eq_true, ite_false, List.mem_map] at hms
            obtain ⟨q, hq, rfl⟩ := hms
            obtain ⟨⟨⟨k1, k2⟩, k3⟩, k4⟩ := h4 q hq
            have k2' : e'.1.set q.1 q.2 ∈ (e1 :: es).map (·.1) := by simpa using k2
            obtain ⟨e2, he2, hset⟩ := List.mem_map.mp k2'
            obtain ⟨g1, g2⟩ := h7 e2 he2
            have hl : e'.1.length = sl.length := (satW_iff.mp h3).1.1
            have hav : Sat (masks fr (avo (zs ++ e2.1))) p := by
              rw [Sat_iff] at hp hp' ⊢
              intro i hi
              have a1 := hp i hi
              have a2 := hp' i hi
              have h16 : p i < 16 := bit_lt (dom_lt _) a1.1
              refine ⟨a1.1, ?_, a1.2.2⟩
              have b1 := a2.2.1
              rw [avo_bit h16] at b1 ⊢
              rw [hset]
              simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not,
                List.mem_cons, List.mem_append, not_or] at b1 ⊢
              refine ⟨b1.1, fun hm => ?_⟩
              rcases List.mem_or_eq_of_mem_set hm with hm | hm
              · exact b1.2.2 hm
              · exact b1.2.1 hm
            have g3 := g2 p hav
            rw [hset] at g3
            have back : cat e'.1 p = upd (cat (e'.1.set q.1 q.2) p) q.1 (e'.1.getD q.1 0) := by
              rw [← cat_set _ _ (by simp; omega), List.set_set]
              congr 1
              rw [getD_eq (by omega), List.set_getElem_self]
            rw [back]
            refine step _ _ _ (by rw [List.length_append]; omega) ?_ ?_ ?_ g3
            · rw [← hset]; exact sat_catW g1 hav
            · rw [← back]; exact sat_catW h3 hp
            · rw [getD_append]
              simp only [k1, ite_true, cat]
              have : q.1 < (e'.1.set q.1 q.2).length := by simp; omega
              simp only [this, ite_true]
              rw [getD_eq this, List.getElem_set_self]
              exact k4
          · exact h7 e' he'
        · intro h; cases h
  obtain ⟨⟨g1, g2⟩, g5⟩ := satW_iff.mp h0
  refine ⟨fun i => (e0.1 ++ e0.2.2).getD i 0, ?_, fun I ext step hI p hp => ?_⟩
  · rw [Sat_iff]
    intro i hi
    have := g2 i hi
    refine ⟨this.2.1, ?_, this.2.2⟩
    rw [avo_bit this.1]
    have h6 : i < (e0.1 ++ e0.2.2).length := by rw [g1]; exact hi
    have h7 : (e0.1 ++ e0.2.2).getD i 0 ∈ e0.1 ++ e0.2.2 := by rw [getD_eq h6]; exact List.getElem_mem h6
    rw [List.contains_eq_mem, decide_eq_false (g5 _ h7)]; rfl
  · have h2 := h1 I ext step hI
    -- the fixed cells of `p`
    have hD : (List.range sl.length).map p ∈ es.map (·.1) := by
      have hp' := Sat_iff.mp hp
      have key : ∀ (ts ps : List Nat), covW.go zs (es.map (·.1)) ts ps = true →
          ps = (List.range ps.length).map p → sl.drop ps.length = ts → ps.length ≤ sl.length →
          (List.range sl.length).map p ∈ es.map (·.1) := by
        intro ts
        induction ts with
        | nil =>
          intro ps h h3 h4 h5
          simp only [covW.go, List.contains_eq_mem, decide_eq_true_eq] at h
          have : ps.length = sl.length := by
            have := List.drop_eq_nil_iff.mp h4; omega
          rw [h3, this] at h
          exact h
        | cons t ts ih =>
          intro ps h h3 h4 h5
          have h6 : ps.length < sl.length := by
            apply Classical.byContradiction
            intro h6
            rw [List.drop_eq_nil_of_le (by omega)] at h4; cases h4
          rw [List.drop_eq_getElem_cons h6, List.cons.injEq] at h4
          have h7 := hp' ps.length (by rw [List.length_append]; omega)
          rw [getD_append, ite_eq_left h6, getD_eq h6, h4.1] at h7
          have h16 : p ps.length < 16 := bit_lt (dom_lt _) h7.1
          simp only [covW.go, List.all_eq_true, List.mem_range, Bool.or_eq_true,
            Bool.not_eq_true'] at h
          have hn : ¬ ps.contains (p ps.length) = true := by
            rw [List.contains_eq_mem, decide_eq_true_eq, h3]
            intro h8
            obtain ⟨j, hj, e⟩ := List.mem_map.mp h8
            have hj := List.mem_range.mp hj
            simp only [List.length_map, List.length_range] at e
            exact h7.2.2 j hj e
          have h9 := ((h _ h16).resolve_left (by
            rintro ((h | h) | h)
            · rw [h7.1] at h; cases h
            · exact hn h
            · have h10 := h7.2.1
              rw [avo_bit h16, h] at h10; cases h10))
          refine ih (ps ++ [p ps.length]) h9 ?_ ?_ ?_
          · rw [List.length_append, List.length_singleton, List.range_succ, List.map_append, ← h3]
            rfl
          · rw [List.length_append, List.length_singleton]; exact h4.2
          · rw [List.length_append, List.length_singleton]; omega
      exact key sl [] hc (by simp) (by simp) (by simp)
    obtain ⟨e, he, hpe⟩ := List.mem_map.mp hD
    obtain ⟨g3, g4⟩ := h2 e he
    have hl : e.1.length = sl.length := (satW_iff.mp g3).1.1
    have hcat : cat e.1 (fun i => p (i + sl.length)) = p := by
      funext i
      simp only [cat, hl]
      split
      · rename_i hi
        rw [getD_eq (by omega)]
        simp only [hpe, List.getElem_map, List.getElem_range]
      · congr 1; omega
    rw [← hcat]
    apply g4
    have hp' := Sat_iff.mp hp
    rw [Sat_iff]
    intro i hi
    have := hp' (i + sl.length) (by rw [List.length_append]; omega)
    rw [getD_append, ite_eq_right (by omega), Nat.add_sub_cancel] at this
    have h16 : p (i + sl.length) < 16 := bit_lt (dom_lt _) this.1
    refine ⟨this.1, ?_, fun j hj => this.2.2 _ (by omega)⟩
    rw [avo_bit h16, hpe]
    have h11 := this.2.1
    rw [avo_bit h16] at h11
    simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not, List.mem_append, not_or, List.mem_map,
      List.mem_range, not_exists, not_and] at h11 ⊢
    exact ⟨h11, fun j hj => this.2.2 j (by omega)⟩

theorem fw_nil {zs fr : List Nat} : ∀ e, e ∈ ([] : List Entry) → ∃ k, chkW zs fr k e = true :=
  fun _ h => by cases h

theorem fw_cons {zs fr : List Nat} {e0 : Entry} {es : List Entry} (k : Nat)
    (h : chkW zs fr k e0 = true) (h' : ∀ e, e ∈ es → ∃ k, chkW zs fr k e = true) :
    ∀ e, e ∈ e0 :: es → ∃ k, chkW zs fr k e = true := by
  intro e he
  rcases List.mem_cons.mp he with rfl | he
  · exact ⟨k, h⟩
  · exact h' e he

/-- Contents without walls. -/
theorem contW_nil {ts : List Nat} (h : Cont ts) : ContW [] ts := by
  have : avo [] = 0xffff := by decide
  unfold ContW; rw [this]; exact h

end Chess.RegW
