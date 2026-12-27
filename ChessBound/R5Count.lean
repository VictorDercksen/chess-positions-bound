import ChessBound.R5Facts
/-!
# Counting the boards with given squares of the kings
-/

namespace Chess.R5
open Count

/-- The officers of a shape with their classes. -/
def ofl (u : Nat → Nat → Sh) (F R df dr : Nat) : List Of :=
  (opos u).map fun p => ⟨mcls u F R p.1 p.2, dcls df dr p.1 p.2, (p.1 + p.2) % 2 == 0⟩

/-- The pieces of a board on the squares of its officers. -/
def tau (b : Board) : List Piece := (opos (ub b)).map (pcAt b)

/-! ## Small counts -/

theorem countP_le_one {α : Type} (l : List α) (hn : l.Nodup) (q : α → Bool)
    (h : ∀ x ∈ l, ∀ y ∈ l, q x = true → q y = true → x = y) : l.countP q ≤ 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at hn
    have ih := ih hn.2 fun x hx y hy => h x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)
    rw [List.countP_cons]
    by_cases ha : q a = true
    · have : l.countP q = 0 := by
        rw [List.countP_eq_zero]
        intro x hx hq
        have := h a List.mem_cons_self x (List.mem_cons_of_mem _ hx) ha hq
        exact hn.1 (this ▸ hx)
      rw [this, ite_eq_left ha]; omega
    · rw [ite_eq_right ha]; exact ih

theorem countP_le_code {α : Type} (l : List α) (hn : l.Nodup) (q : α → Bool) (code : α → Nat) (k : Nat)
    (h1 : ∀ x ∈ l, q x = true → code x < k)
    (h : ∀ x ∈ l, ∀ y ∈ l, q x = true → q y = true → code x = code y → x = y) : l.countP q ≤ k := by
  have h2 : ∀ j, l.countP (fun x => q x && decide (code x = j)) ≤ 1 := by
    intro j
    apply countP_le_one l hn
    intro x hx y hy hqx hqy
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hqx hqy
    exact h x hx y hy hqx.1 hqy.1 (hqx.2.trans hqy.2.symm)
  have h3 : l.countP q ≤ S (List.range k) fun j => l.countP fun x => q x && decide (code x = j) := by
    simp only [countP_eq_S]
    rw [S_comm]
    apply S_mono; intro x hx
    by_cases hq : q x = true
    · have := S_le_of_mem (List.mem_range.2 (h1 x hx hq)) fun j => if (q x && decide (code x = j)) = true then 1 else 0
      simpa [hq] using this
    · rw [ite_eq_right hq]; exact Nat.zero_le _
  refine Nat.le_trans h3 (Nat.le_trans (S_mono fun j _ => h2 j) ?_)
  rw [S_const, List.length_range]; omega

/-! ## The classes are few -/

/-- Direction of a line class: 0 to 3. -/
def dirc (F R : Nat) (p : Nat × Nat) : Nat :=
  if p.1 = F then (if p.2 < R then 0 else 1)
  else if lineOf F R p.1 p.2 = some 1 then (if p.1 < F then 2 else 3)
  else (if lineOf F R p.1 p.2 = some 0 then 0 else 1) + (if p.1 < F then 0 else 2)

theorem mcls_o {u : Nat → Nat → Sh} {F R f r : Nat} (h : mcls u F R f r = .o) :
    (f = F ∧ (if r < R then vert u F (r + 1) R else vert u F (R + 1) r) = true) ∨
    (f ≠ F ∧ lineOf F R f r = some 1 ∧ opn u F R (decide (F < f)) 1 (absd f F - 1) = true) := by
  unfold mcls at h
  by_cases h1 : f = F
  · rw [ite_eq_left h1] at h
    left; refine ⟨h1, ?_⟩
    apply Classical.byContradiction; intro h2
    rw [ite_eq_right h2] at h; cases h
  · rw [ite_eq_right h1] at h
    right; refine ⟨h1, ?_⟩
    cases hl : lineOf F R f r with
    | none => rw [hl] at h; dsimp only at h; split at h <;> cases h
    | some t =>
      rw [hl] at h; dsimp only at h
      split at h
      · rename_i ho
        split at h
        · rename_i ht; subst ht; exact ⟨rfl, ho⟩
        · cases h
      · cases h

theorem mcls_g {u : Nat → Nat → Sh} {F R f r : Nat} (h : mcls u F R f r = .g) :
    f ≠ F ∧ ∃ t, t ≠ 1 ∧ lineOf F R f r = some t ∧ opn u F R (decide (F < f)) t (absd f F - 1) = true := by
  unfold mcls at h
  by_cases h1 : f = F
  · rw [ite_eq_left h1] at h; repeat' split at h
    all_goals cases h
  · rw [ite_eq_right h1] at h
    refine ⟨h1, ?_⟩
    cases hl : lineOf F R f r with
    | none => rw [hl] at h; dsimp only at h; split at h <;> cases h
    | some t =>
      rw [hl] at h; dsimp only at h
      split at h
      · rename_i ho
        split at h
        · cases h
        · rename_i ht; exact ⟨t, ht, rfl, ho⟩
      · cases h

/-- Two men that are both first on the same line are the same. -/
theorem line_unique {u : Nat → Nat → Sh} {F R t : Nat} {f r f' r' : Nat} (hr : r < 8) (hr' : r' < 8)
    (hf : f ≠ F) (hf' : f' ≠ F) (hs : f < F ↔ f' < F) (h : lineOf F R f r = some t) (h' : lineOf F R f' r' = some t)
    (ho : opn u F R (decide (F < f)) t (absd f F - 1) = true)
    (ho' : opn u F R (decide (F < f')) t (absd f' F - 1) = true)
    (hm : u f r = .m) (hm' : u f' r' = .m) : f = f' ∧ r = r' := by
  obtain ⟨_, k1, _⟩ := lineOf_rk F R hf hr h
  obtain ⟨_, k2, _⟩ := lineOf_rk F R hf' hr' h'
  have key : ∀ {f r f' r' : Nat}, f ≠ F → f' ≠ F → (f < F ↔ f' < F) → rk R t (absd f F) = some r →
      opn u F R (decide (F < f')) t (absd f' F - 1) = true → u f r = .m → ¬ absd f F < absd f' F := by
    intro f r f' r' h1 h2 h3 h4 h5 h6 h7
    have h8 := opn_all h5 (absd f F) (by unfold absd; omega) (by omega) r h4
    have : fl' F (decide (F < f')) (absd f F) = f := by
      unfold fl' absd
      by_cases h9 : F < f'
      · simp only [decide_eq_true h9, ite_true]; omega
      · simp only [decide_eq_false h9, Bool.false_eq_true, ite_false]; omega
    rw [this, h6] at h8; cases h8
  have a1 := key (r' := r') hf hf' hs k1 ho' hm
  have a2 := key (r' := r) hf' hf hs.symm k2 ho hm'
  have e : absd f F = absd f' F := by omega
  rw [e, k2] at k1
  refine ⟨by unfold absd at e; omega, by cases k1; rfl⟩

/-- Squares at a knight's move, by position. -/
def kcode (F R : Nat) (p : Nat × Nat) : Nat :=
  (if p.1 < F then 0 else 1) + 2 * (if p.2 < R then 0 else 1) + 4 * (if absd p.1 F = 1 then 0 else 1)

theorem few_ofl (u : Nat → Nat → Sh) {F R df dr : Nat} (hF : F < 8) (hR : R < 8) (hdf : df < 8) (hdr : dr < 8)
    (hM : u F R ≠ .m) (hD : u df dr ≠ .m) : Few (ofl u F R df dr) := by
  have hn := opos_nodup u
  have cnt : ∀ q : Of → Bool, (ofl u F R df dr).countP q =
      (opos u).countP fun p => q ⟨mcls u F R p.1 p.2, dcls df dr p.1 p.2, (p.1 + p.2) % 2 == 0⟩ := by
    intro q; unfold ofl; rw [List.countP_map]; rfl
  have notK : ∀ p ∈ opos u, ¬(p.1 = F ∧ p.2 = R) := by
    rintro p hp ⟨h1, h2⟩; have := (mem_opos hp).2.2; rw [h1, h2] at this; exact hM this
  have notD : ∀ p ∈ opos u, ¬(p.1 = df ∧ p.2 = dr) := by
    rintro p hp ⟨h1, h2⟩; have := (mem_opos hp).2.2; rw [h1, h2] at this; exact hD this
  -- first men in a column
  have vuniq : ∀ {r r' : Nat}, r < 8 → r' < 8 → r ≠ R → r' ≠ R → (r < R ↔ r' < R) →
      (if r < R then vert u F (r + 1) R else vert u F (R + 1) r) = true →
      (if r' < R then vert u F (r' + 1) R else vert u F (R + 1) r') = true →
      u F r = .m → u F r' = .m → r = r' := by
    intro r r' h1 h2 h3 h4 h5 h6 h7 h8 h9
    apply Classical.byContradiction; intro hne
    by_cases hr : r < R
    · rw [ite_eq_left hr] at h6
      rw [ite_eq_left (h5.1 hr)] at h7
      by_cases h10 : r < r'
      · have := vert_all h6 r' h2 (by omega) (h5.1 hr); rw [h9] at this; cases this
      · have := vert_all h7 r h1 (by omega) hr; rw [h8] at this; cases this
    · rw [ite_eq_right hr] at h6
      rw [ite_eq_right (fun h => hr (h5.2 h))] at h7
      by_cases h10 : r < r'
      · have := vert_all h7 r h1 (by omega) h10; rw [h8] at this; cases this
      · have := vert_all h6 r' h2 (by omega) (by omega); rw [h9] at this; cases this
  have kn : ∀ {F R : Nat} {x y : Nat × Nat}, absd x.1 F * absd x.2 R = 2 → absd y.1 F * absd y.2 R = 2 →
      kcode F R x = kcode F R y → x = y := by
    intro F R x y h1 h2 h3
    have h1 := mul_two h1; have h2 := mul_two h2
    unfold kcode at h3; unfold absd at *
    apply Prod.ext
    · split at h3 <;> split at h3 <;> split at h3 <;> split at h3 <;> split at h3 <;> split at h3 <;> omega
    · split at h3 <;> split at h3 <;> split at h3 <;> split at h3 <;> split at h3 <;> split at h3 <;> omega
  have klt : ∀ (F R : Nat) (x : Nat × Nat), kcode F R x < 8 := by
    intro F R x; unfold kcode; split <;> split <;> split <;> omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [cnt]
    refine countP_le_code _ hn _ (dirc F R) 4 (fun p _ _ => ?_) (fun x hx y hy hqx hqy hc => ?_)
    · unfold dirc; repeat' split
      all_goals omega
    · simp only [decide_eq_true_eq] at hqx hqy
      obtain ⟨x1, x2, xm⟩ := mem_opos hx
      obtain ⟨y1, y2, ym⟩ := mem_opos hy
      have kx := notK x hx; have ky := notK y hy
      obtain ⟨xf, xr⟩ := x; obtain ⟨yf, yr⟩ := y
      simp only at *
      rcases mcls_o hqx with ⟨a1, a2⟩ | ⟨a1, a2, a3⟩ <;> rcases mcls_o hqy with ⟨b1, b2⟩ | ⟨b1, b2, b3⟩
      · subst a1; subst b1
        have : xr = yr := by
          refine vuniq x2 y2 (fun e => kx ⟨rfl, e⟩) (fun e => ky ⟨rfl, e⟩) ?_ a2 b2 xm ym
          unfold dirc at hc; simp only [ite_true] at hc
          split at hc <;> split at hc <;> omega
        rw [this]
      · exfalso; unfold dirc at hc; simp only [a1, b1, b2, ite_true, ite_false] at hc
        split at hc <;> split at hc <;> omega
      · exfalso; unfold dirc at hc; simp only [a1, b1, a2, ite_true, ite_false] at hc
        split at hc <;> split at hc <;> omega
      · have hs : xf < F ↔ yf < F := by
          unfold dirc at hc; simp only [a1, b1, a2, b2, ite_true, ite_false] at hc
          split at hc <;> split at hc <;> omega
        obtain ⟨e1, e2⟩ := line_unique x2 y2 a1 b1 hs a2 b2 a3 b3 xm ym
        rw [e1, e2]
  · rw [cnt]
    refine countP_le_code _ hn _ (dirc F R) 4 (fun p _ _ => ?_) (fun x hx y hy hqx hqy hc => ?_)
    · unfold dirc; repeat' split
      all_goals omega
    · simp only [decide_eq_true_eq] at hqx hqy
      obtain ⟨x1, x2, xm⟩ := mem_opos hx
      obtain ⟨y1, y2, ym⟩ := mem_opos hy
      obtain ⟨xf, xr⟩ := x; obtain ⟨yf, yr⟩ := y
      simp only at *
      obtain ⟨a1, t, a4, a2, a3⟩ := mcls_g hqx
      obtain ⟨b1, t', b4, b2, b3⟩ := mcls_g hqy
      have ht := (lineOf_rk F R a1 x2 a2).1
      have ht' := (lineOf_rk F R b1 y2 b2).1
      unfold dirc at hc
      simp only [a1, b1, a2, b2, ite_false, Option.some.injEq, a4, b4] at hc
      have hs : xf < F ↔ yf < F := by
        split at hc <;> split at hc <;> split at hc <;> split at hc <;> omega
      have he : t = t' := by
        split at hc <;> split at hc <;> split at hc <;> split at hc <;> omega
      subst he
      obtain ⟨e1, e2⟩ := line_unique x2 y2 a1 b1 hs a2 b2 a3 b3 xm ym
      rw [e1, e2]
  · rw [cnt]
    refine countP_le_code _ hn _ (kcode F R) 8 (fun p _ _ => klt F R p) (fun x hx y hy hqx hqy hc => ?_)
    have hk : ∀ f r, mcls u F R f r = .h → absd f F * absd r R = 2 := by
      intro f r h
      unfold mcls at h
      by_cases h1 : f = F
      · rw [ite_eq_left h1] at h; repeat' split at h
        all_goals cases h
      · rw [ite_eq_right h1] at h
        split at h
        · split at h
          · split at h <;> cases h
          · cases h
        · split at h
          · rename_i h2; exact h2
          · cases h
    simp only [decide_eq_true_eq] at hqx hqy
    exact kn (hk _ _ hqx) (hk _ _ hqy) hc
  · -- squares beside the other king
    have hc := cnt fun x => decide (x.d = .o)
    rw [hc]
    refine countP_le_code _ hn _ (fun p => if p.1 < df then 0 else if df < p.1 then 1 else if p.2 < dr then 2 else 3) 4
      (fun p _ _ => by repeat' split
                       all_goals omega) (fun x hx y hy hqx hqy hc => ?_)
    simp only [decide_eq_true_eq] at hqx hqy
    have hx := notD x hx; have hy := notD y hy
    have hk : ∀ f r, dcls df dr f r = .o → absd f df ≤ 1 ∧ absd r dr ≤ 1 ∧ (f = df ∨ r = dr) := by
      intro f r h; unfold dcls at h
      split at h
      · rename_i h1; split at h
        · rename_i h2; exact ⟨h1.1, h1.2, h2⟩
        · cases h
      · split at h <;> cases h
    have a := hk _ _ hqx; have b := hk _ _ hqy
    unfold absd at a b
    apply Prod.ext <;> (repeat' split at hc) <;> omega
  · have hc := cnt fun x => decide (x.d = .g)
    rw [hc]
    refine countP_le_code _ hn _ (fun p => (if p.1 < df then 0 else 1) + if p.2 < dr then 0 else 2) 4
      (fun p _ _ => by repeat' split
                       all_goals omega) (fun x hx y hy hqx hqy hc => ?_)
    simp only [decide_eq_true_eq] at hqx hqy
    have hk : ∀ f r, dcls df dr f r = .g → absd f df ≤ 1 ∧ absd r dr ≤ 1 ∧ ¬(f = df ∨ r = dr) := by
      intro f r h; unfold dcls at h
      split at h
      · rename_i h1; split at h
        · cases h
        · rename_i h2; exact ⟨h1.1, h1.2, h2⟩
      · split at h <;> cases h
    have a := hk _ _ hqx; have b := hk _ _ hqy
    unfold absd at a b
    apply Prod.ext <;> (repeat' split at hc) <;> omega
  · have hc := cnt fun x => decide (x.d = .h)
    rw [hc]
    refine countP_le_code _ hn _ (kcode df dr) 8 (fun p _ _ => klt df dr p) (fun x hx y hy hqx hqy hc => ?_)
    have hk : ∀ f r, dcls df dr f r = .h → absd f df * absd r dr = 2 := by
      intro f r h; unfold dcls at h
      split at h
      · split at h <;> cases h
      · split at h
        · rename_i h2; exact h2
        · cases h
    simp only [decide_eq_true_eq] at hqx hqy
    exact kn (hk _ _ hqx) (hk _ _ hqy) hc

end Chess.R5
