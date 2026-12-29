import ChessSolve.Won.Region.RegWin

/-!
# From the checks to contents of a window

The first men of a content (none, one or two) are kept on fixed cells in each check, the other
men, at most five, are free. The checks are ordered: a check starts from the placements from
which one of the fixed men can step to cells that were settled before.
-/

namespace Chess.WonRegion

/-- The fixed cells; the steps of a fixed man to settled cells; a first placement of the free
men, used if there is no such step. -/
abbrev Entry := List Nat × List (Nat × Nat) × List Nat

/-- The cells that are not in the list. -/
def avo (ps : List Nat) : Nat := (List.range 16).foldl (fun a i => if ps.contains i then a else a + 2 ^ i) 0

def seedL (fr : List Nat) (e : Entry) : List (List Nat) :=
  if e.2.1.isEmpty then [e.2.2.map (2 ^ ·)]
  else e.2.1.map fun q => masks fr (avo (q.2 :: e.1))

noncomputable def chkE (fr : List Nat) (k : Nat) (e : Entry) : Bool := chk fr (avo e.1) (seedL fr e) k

/-- The cells are different and fit the types. -/
def satB (ts ps : List Nat) : Bool :=
  ps.length == ts.length && (List.range ts.length).all fun i =>
    decide (ps.getD i 0 < 16) && (dom (ts.getD i 0)).testBit (ps.getD i 0) &&
    (List.range i).all fun j => ps.getD j 0 != ps.getD i 0

/-- The order of the checks (the last one is the head). -/
def ordB (sl fr : List Nat) : List Entry → Bool
  | [] => false
  | [e] => e.2.1.isEmpty && satB (sl ++ fr) (e.1 ++ e.2.2) && e.1.length == sl.length
  | e :: es => !e.2.1.isEmpty && ordB sl fr es && satB sl e.1 && e.2.1.all fun q =>
      decide (q.1 < sl.length) && (es.map (·.1)).contains (e.1.set q.1 q.2) &&
      decide (q.2 < 16) && stp (sl.getD q.1 0) q.2 (e.1.getD q.1 0)

/-- All choices of the fixed cells occur. -/
def covB : List Nat → List Nat → List (List Nat) → Bool
  | ts, ps, D =>
    let rec go : List Nat → List Nat → Bool
      | [], ps => D.contains ps
      | t :: ts, ps => (List.range 16).all fun a =>
          !(dom t).testBit a || ps.contains a || go ts (ps ++ [a])
    go ts ps

theorem avo_bit {ps : List Nat} {i : Nat} (hi : i < 16) : (avo ps).testBit i = !ps.contains i := by
  have key : ∀ (f : Nat → Bool) (n a : Nat), a < 2 ^ n → ∀ i,
      ((List.range' n (16 - n)).foldl (fun a i => if f i then a else a + 2 ^ i) a).testBit i =
        if i < n then a.testBit i else decide (i < 16) && !f i := by
    intro f n
    generalize hk : 16 - n = k
    induction k generalizing n with
    | zero =>
      intro a ha i
      simp only [List.range'_zero, List.foldl_nil]
      split
      · rfl
      · rename_i h
        have : ¬ i < 16 := by omega
        rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega)))]
        simp [this]
    | succ k ih =>
      intro a ha i
      rw [List.range'_succ, List.foldl_cons, ih (n + 1) (by omega)]
      · by_cases h1 : i < n
        · have h2 : i < n + 1 := by omega
          simp only [h1, h2, ite_true]
          split
          · rfl
          · rw [Nat.add_comm, Nat.testBit_two_pow_add_gt h1]
        · by_cases h3 : i = n
          · subst h3
            have h16 : i < 16 := by omega
            simp only [Nat.lt_succ_self, ite_true, Nat.lt_irrefl, ite_false, h16, decide_true,
              Bool.true_and]
            split
            · rename_i hf; rw [hf, Nat.testBit_lt_two_pow ha]; rfl
            · rename_i hf
              rw [Nat.add_comm, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow ha]
              simpa using hf
          · have h2 : ¬ i < n + 1 := by omega
            simp [h1, h2]
      · rw [Nat.pow_succ]; split <;> omega
  have := key (fun i => ps.contains i) 0 0 (by simp) i
  simp only [Nat.sub_zero, Nat.not_lt_zero, ite_false, hi, decide_true, Bool.true_and] at this
  rw [avo, List.range_eq_range']
  exact this

/-- Fixed men on `ps`, then the free men. -/
def cat (ps : List Nat) (p : Nat → Nat) : Nat → Nat := fun i =>
  if i < ps.length then ps.getD i 0 else p (i - ps.length)

theorem satB_iff {ts ps : List Nat} : satB ts ps = true ↔ ps.length = ts.length ∧
    ∀ i, i < ts.length → ps.getD i 0 < 16 ∧ (dom (ts.getD i 0)).testBit (ps.getD i 0) = true ∧
      ∀ j, j < i → ps.getD j 0 ≠ ps.getD i 0 := by
  simp only [satB, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    decide_eq_true_eq, bne_iff_ne, and_assoc]

theorem Sat_iff {ts : List Nat} {av : Nat} {p : Nat → Nat} : Sat (masks ts av) p ↔
    ∀ i, i < ts.length → (dom (ts.getD i 0)).testBit (p i) = true ∧ av.testBit (p i) = true ∧
      ∀ j, j < i → p j ≠ p i := by
  have hl : (masks ts av).length = ts.length := by simp [masks]
  simp only [Sat, hl]
  constructor
  · intro h i hi
    have := h i hi
    rw [masks_get hi, Nat.testBit_and, Bool.and_eq_true] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  · intro h i hi
    have := h i hi
    rw [masks_get hi, Nat.testBit_and, Bool.and_eq_true]
    exact ⟨⟨this.1, this.2.1⟩, this.2.2⟩

theorem ffff_bit {i : Nat} (h : i < 16) : (0xffff : Nat).testBit i = true := by
  rw [show 0xffff = 2 ^ 16 - 1 from rfl, Nat.testBit_two_pow_sub_one]; simpa using h

theorem getD_append {l l' : List Nat} (i : Nat) : (l ++ l').getD i 0 =
    if i < l.length then l.getD i 0 else l'.getD (i - l.length) 0 := by
  simp only [List.getD_eq_getElem?_getD]
  split
  · rw [List.getElem?_append_left (by assumption)]
  · rw [List.getElem?_append_right (by omega)]

/-- A placement of all men, put together from fixed and free men. -/
theorem sat_cat {sl fr ps : List Nat} (hp : satB sl ps = true) {p : Nat → Nat}
    (h : Sat (masks fr (avo ps)) p) : Sat (masks (sl ++ fr) 0xffff) (cat ps p) := by
  obtain ⟨hl, hp⟩ := satB_iff.mp hp
  rw [Sat_iff] at h ⊢
  intro i hi
  rw [List.length_append] at hi
  rw [getD_append]
  by_cases h1 : i < sl.length
  · have h2 := hp i h1
    have h1' : i < ps.length := by omega
    simp only [cat, h1, h1', ite_true]
    refine ⟨h2.2.1, ffff_bit h2.1, fun j hj => ?_⟩
    have hj' : j < ps.length := by omega
    simp only [hj', ite_true]; exact h2.2.2 j hj
  · have h1' : ¬ i < ps.length := by omega
    have h2 := h (i - ps.length) (by omega)
    have h16 : p (i - ps.length) < 16 := bit_lt (dom_lt _) h2.1
    simp only [cat, h1, h1', ite_false]
    refine ⟨by rw [← hl]; exact h2.1, ffff_bit h16, fun j hj => ?_⟩
    split
    · rename_i hj'
      intro e
      have h3 := h2.2.1
      rw [avo_bit h16, ← e, Bool.not_eq_true'] at h3
      have : ps.getD j 0 ∈ ps := by rw [getD_eq hj']; exact List.getElem_mem hj'
      rw [List.contains_eq_mem, decide_eq_false_iff_not] at h3
      exact h3 this
    · exact h2.2.2 _ (by omega)

theorem cat_upd (ps : List Nat) (p : Nat → Nat) (i a : Nat) :
    cat ps (upd p i a) = upd (cat ps p) (i + ps.length) a := by
  funext j
  simp only [cat, upd]
  by_cases h1 : j < ps.length
  · have : j ≠ i + ps.length := by omega
    simp [h1, this]
  · by_cases h2 : j = i + ps.length
    · subst h2
      rw [ite_eq_right h1, ite_eq_left (by omega), ite_eq_left rfl]
    · have : j - ps.length ≠ i := by omega
      simp [h1, h2, this]

theorem cat_set {ps : List Nat} (p : Nat → Nat) {i : Nat} (a : Nat) (hi : i < ps.length) :
    cat (ps.set i a) p = upd (cat ps p) i a := by
  funext j
  simp only [cat, upd, List.length_set]
  by_cases h1 : j < ps.length
  · simp only [h1, ite_true, List.getD_eq_getElem?_getD, List.getElem?_set]
    by_cases h2 : i = j
    · subst h2; simp [h1]
    · simp [h2, Ne.symm h2]
  · have : j ≠ i := by omega
    simp [h1, this]

theorem cont_of {sl fr : List Nat} {es : List Entry} (ho : ordB sl fr es = true)
    (hr : ∀ e, e ∈ es → ∃ k, chkE fr k e = true) (hc : covB sl [] (es.map (·.1)) = true) :
    Cont (sl ++ fr) := by
  -- the first placement
  obtain ⟨e0, h0, h1⟩ : ∃ e0 : Entry, satB (sl ++ fr) (e0.1 ++ e0.2.2) = true ∧
      (∀ I : (Nat → Nat) → Prop,
        (∀ p q, (∀ i, i < (sl ++ fr).length → p i = q i) → I p → I q) →
        (∀ p i a, i < (sl ++ fr).length → Sat (masks (sl ++ fr) 0xffff) p →
          Sat (masks (sl ++ fr) 0xffff) (upd p i a) →
          stp ((sl ++ fr).getD i 0) (p i) a = true → I p → I (upd p i a)) →
        I (fun i => (e0.1 ++ e0.2.2).getD i 0) →
        ∀ e, e ∈ es → satB sl e.1 = true ∧
          ∀ p, Sat (masks fr (avo e.1)) p → I (cat e.1 p)) := by
    clear hc
    -- one check
    have one : ∀ I : (Nat → Nat) → Prop,
        (∀ p q, (∀ i, i < (sl ++ fr).length → p i = q i) → I p → I q) →
        (∀ p i a, i < (sl ++ fr).length → Sat (masks (sl ++ fr) 0xffff) p →
          Sat (masks (sl ++ fr) 0xffff) (upd p i a) →
          stp ((sl ++ fr).getD i 0) (p i) a = true → I p → I (upd p i a)) →
        ∀ e : Entry, satB sl e.1 = true → (∃ k, chkE fr k e = true) →
        (∀ ms, ms ∈ seedL fr e → ∀ p, Sat (masks fr (avo e.1)) p → Sat ms p → I (cat e.1 p)) →
        ∀ p, Sat (masks fr (avo e.1)) p → I (cat e.1 p) := by
      rintro I ext step e he ⟨k, hk⟩ hs
      have hl : e.1.length = sl.length := (satB_iff.mp he).1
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
        refine step _ _ _ (by rw [List.length_append]; omega) (sat_cat he h1) ?_ ?_ h4
        · rw [← cat_upd]; exact sat_cat he h2
        · rw [getD_append, hl]
          have : ¬ i + sl.length < sl.length := by omega
          simp only [this, ite_false, cat, hl, Nat.add_sub_cancel]
          exact h3
    induction es with
    | nil => cases ho
    | cons e es ih =>
      cases es with
      | nil =>
        simp only [ordB, Bool.and_eq_true, beq_iff_eq] at ho
        obtain ⟨⟨h1, h2⟩, h3⟩ := ho
        refine ⟨e, h2, fun I ext step hI e' he' => ?_⟩
        simp only [List.mem_singleton] at he'
        subst he'
        obtain ⟨g1, g2⟩ := satB_iff.mp h2
        rw [List.length_append, List.length_append] at g1
        have hs : satB sl e'.1 = true := by
          rw [satB_iff]
          refine ⟨h3, fun i hi => ?_⟩
          have := g2 i (by rw [List.length_append]; omega)
          simp only [getD_append, hi, h3, ite_true] at this
          refine ⟨this.1, this.2.1, fun j hj => ?_⟩
          have h5 := this.2.2 j hj
          have h6 : j < sl.length := by omega
          simpa [h6] using h5
        refine ⟨hs, one I ext step e' hs (hr e' (by simp)) ?_⟩
        intro ms hms p _ hp
        simp only [seedL, h1, ite_true, List.mem_singleton] at hms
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
        rw [ordB] at ho
        · simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at ho
          obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := ho
          obtain ⟨e0, h5, h6⟩ := ih h2 fun e he => hr e (by simp [he])
          refine ⟨e0, h5, fun I ext step hI => ?_⟩
          have h7 := h6 I ext step hI
          intro e' he'
          rcases List.mem_cons.mp he' with rfl | he'
          · refine ⟨h3, one I ext step e' h3 (hr e' (by simp)) ?_⟩
            intro ms hms p hp hp'
            simp only [seedL, h1, Bool.false_eq_true, ite_false, List.mem_map] at hms
            obtain ⟨q, hq, rfl⟩ := hms
            obtain ⟨⟨⟨k1, k2⟩, k3⟩, k4⟩ := h4 q hq
            have k2' : e'.1.set q.1 q.2 ∈ (e1 :: es).map (·.1) := by simpa using k2
            obtain ⟨e2, he2, hset⟩ := List.mem_map.mp k2'
            obtain ⟨g1, g2⟩ := h7 e2 he2
            have hl : e'.1.length = sl.length := (satB_iff.mp h3).1
            have hav : Sat (masks fr (avo e2.1)) p := by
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
                List.mem_cons, not_or] at b1 ⊢
              intro hm
              rcases List.mem_or_eq_of_mem_set hm with hm | hm
              · exact b1.2 hm
              · exact b1.1 hm
            have g3 := g2 p hav
            rw [hset] at g3
            have back : cat e'.1 p = upd (cat (e'.1.set q.1 q.2) p) q.1 (e'.1.getD q.1 0) := by
              rw [← cat_set _ _ (by simp; omega), List.set_set]
              congr 1
              rw [getD_eq (by omega), List.set_getElem_self]
            rw [back]
            refine step _ _ _ (by rw [List.length_append]; omega) ?_ ?_ ?_ g3
            · rw [← hset]; exact sat_cat g1 hav
            · rw [← back]; exact sat_cat h3 hp
            · rw [getD_append]
              simp only [k1, ite_true, cat]
              have : q.1 < (e'.1.set q.1 q.2).length := by simp; omega
              simp only [this, ite_true]
              rw [getD_eq this, List.getElem_set_self]
              exact k4
          · exact h7 e' he'
        · intro h; cases h
  obtain ⟨g1, g2⟩ := satB_iff.mp h0
  refine ⟨fun i => (e0.1 ++ e0.2.2).getD i 0, ?_, fun I ext step hI p hp => ?_⟩
  · rw [Sat_iff]
    intro i hi
    have := g2 i hi
    exact ⟨this.2.1, ffff_bit this.1, this.2.2⟩
  · have h2 := h1 I ext step hI
    -- the fixed cells of `p`
    have hD : (List.range sl.length).map p ∈ es.map (·.1) := by
      have hp' := Sat_iff.mp hp
      have key : ∀ (ts ps : List Nat), covB.go (es.map (·.1)) ts ps = true →
          ps = (List.range ps.length).map p → sl.drop ps.length = ts → ps.length ≤ sl.length →
          (List.range sl.length).map p ∈ es.map (·.1) := by
        intro ts
        induction ts with
        | nil =>
          intro ps h h3 h4 h5
          simp only [covB.go, List.contains_eq_mem, decide_eq_true_eq] at h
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
          simp only [covB.go, List.all_eq_true, List.mem_range, Bool.or_eq_true,
            Bool.not_eq_true'] at h
          have hn : ¬ ps.contains (p ps.length) = true := by
            rw [List.contains_eq_mem, decide_eq_true_eq, h3]
            intro h8
            obtain ⟨j, hj, e⟩ := List.mem_map.mp h8
            have hj := List.mem_range.mp hj
            simp only [List.length_map, List.length_range] at e
            exact h7.2.2 j hj e
          have h9 := ((h _ h16).resolve_left (by
            rintro (h | h)
            · rw [h7.1] at h; cases h
            · exact hn h))
          refine ih (ps ++ [p ps.length]) h9 ?_ ?_ ?_
          · rw [List.length_append, List.length_singleton, List.range_succ, List.map_append, ← h3]
            rfl
          · rw [List.length_append, List.length_singleton]; exact h4.2
          · rw [List.length_append, List.length_singleton]; omega
      exact key sl [] hc (by simp) (by simp) (by simp)
    obtain ⟨e, he, hpe⟩ := List.mem_map.mp hD
    obtain ⟨g3, g4⟩ := h2 e he
    have hl : e.1.length = sl.length := (satB_iff.mp g3).1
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
    simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not, List.mem_map,
      List.mem_range, not_exists, not_and]
    intro j hj
    exact this.2.2 j (by omega)

theorem fa_nil {fr : List Nat} : ∀ e, e ∈ ([] : List Entry) → ∃ k, chkE fr k e = true :=
  fun _ h => by cases h

theorem fa_cons {fr : List Nat} {e0 : Entry} {es : List Entry} (k : Nat)
    (h : chkE fr k e0 = true) (h' : ∀ e, e ∈ es → ∃ k, chkE fr k e = true) :
    ∀ e, e ∈ e0 :: es → ∃ k, chkE fr k e = true := by
  intro e he
  rcases List.mem_cons.mp he with rfl | he
  · exact ⟨k, h⟩
  · exact h' e he

end Chess.WonRegion
