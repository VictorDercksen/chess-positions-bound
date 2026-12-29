import ChessSolve.Won.Region.RegReg

/-!
# The region theorem

All boards with the same men on a region are connected, if a window of the region has few men.
-/

namespace Chess.WonRegion
open Chess.Low

variable {P : Position → Prop} {T : Tm} {A : Abs} {c m : Nat}

/-- What stays the same while we move inside a region `Rg` with the frozen squares `F`. -/
structure Ctx (A : Abs) (m : Nat) (Rg F : List Sq) (b : Board) : Prop where
  mem : Mem A b
  bis : ∀ e, bis b e Rg ≤ m
  fz : ∀ f, f ∈ F → Fz b Rg F f

theorem Ctx.re {Rg F : List Sq} (hR : Rg.Nodup) {b b1 : Board} (h : Ctx A m Rg F b)
    (r : Re P T A (rest Rg F) b b1) : Ctx A m Rg F b1 where
  mem := r.mem
  bis e := by
    rw [bis_cg, r.cg _ _ hR fun s hs => (mem_rest.mp hs).1, ← bis_cg]; exact h.bis e
  fz f hf := (h.fz f hf).re hf hR (fun _ hs => hs) r

/-- Neighbouring windows; the frozen squares are not in both. -/
def Edge (F : List Sq) (o o' : Nat) : Prop :=
  adjOK o o' = true ∧ ((∀ f, f ∈ F → f ∉ cells o) ∨ (∀ f, f ∈ F → f ∉ cells o'))

/-- A window of the region. -/
structure Wd (Rg : List Sq) (o : Nat) : Prop where
  org : org o
  sub : ∀ s, s ∈ cells o → s ∈ Rg

theorem ccod_isSome {p q : Option Piece} {s t : Sq} (h : ccod p s = ccod q t) (hp : p.isSome = true) :
    q.isSome = true := by rw [← (ccod_isB h).2.2]; exact hp

/-- To the next window, and a chosen man goes with us. -/
theorem travel (E : Env P T A c m) {Rg F : List Sq} (hR : Rg.Nodup) (hA : ∀ s, s ∈ Rg → A s = FULL)
    {o o' : Nat} (ho : Wd Rg o) (ho' : Wd Rg o') (he : Edge F o o') {b : Board}
    (hb : Ctx A m Rg F b) (h1 : men b (cells o) ≤ c) {q : Sq} (hq : q ∈ cells o) (hqF : q ∉ F)
    : ∃ b1, Re P T A (rest (cells o) F) b b1 ∧ men b1 (cells o') ≤ c ∧
      ∃ q1, q1 ∈ cells o' ∧ q1 ∉ F ∧ ccod (b1 q1) q1 = ccod (b q) q := by
  have ha := he.1
  simp only [adjOK, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at ha
  have hWR : ∀ s, s ∈ rest (cells o) F → s ∈ rest Rg F := fun s h =>
    mem_rest.mpr ⟨ho.sub s (mem_rest.mp h).1, (mem_rest.mp h).2⟩
  have hvF : ∀ y, y ∈ ov o o' → y ∉ F := by
    intro y hy hyF
    rw [mem_ov] at hy
    rcases he.2 with h | h
    · exact h y hyF hy.1
    · exact h y hyF hy.2
  -- a square of the same colour in the common part
  have hv : ∃ v, v ∈ ov o o' ∧ dk v = dk q := by
    cases h : dk q with
    | true => exact ha.1.2
    | false => exact ha.2
  -- the man goes there
  have h2 : ∃ b1 v, Re P T A (rest (cells o) F) b b1 ∧ v ∈ ov o o' ∧ ccod (b1 v) v = ccod (b q) q := by
    by_cases hqo : q ∈ cells o'
    · exact ⟨b, q, Re.refl hb.mem, mem_ov.mpr ⟨hq, hqo⟩, rfl⟩
    · obtain ⟨v, hv, hd⟩ := hv
      refine ⟨sw b q v, v, Re.swap E ho.org (fun s hs => hA s (ho.sub s hs)) hb.mem h1
        (fun e => Nat.le_trans (countP_sub _ (nodup_cells ho.org) ho.sub) (hb.bis e)) hq
        (mem_ov.mp hv).1 (mem_rest.mpr ⟨hq, hqF⟩) (mem_rest.mpr ⟨(mem_ov.mp hv).1, hvF v hv⟩)
        (.inl hd.symm), hv, ?_⟩
      rw [sw_right]; exact ccod_same (.inl hd)
  obtain ⟨b1, v, r1, hv, h3⟩ := h2
  have hb1 := hb.re hR (r1.mono hWR)
  obtain ⟨b2, r2, h4, h5⟩ := push E ho.org ho'.org he.1 hR ho.sub ho'.sub hA he.2 hv 4 b1 r1.mem
    (by rw [men_cg, r1.cg _ _ (nodup_cells ho.org) fun s h => (mem_rest.mp h).1, ← men_cg]; exact h1)
    hb1.bis (fun f hf _ => hb1.fz f hf) (by omega)
  exact ⟨b2, r1.trans r2, h4, v, (mem_ov.mp hv).2, hvF v hv, by rw [h5, h3]⟩

/-- To the next window. -/
theorem travel0 (E : Env P T A c m) {Rg F : List Sq} (hR : Rg.Nodup) (hA : ∀ s, s ∈ Rg → A s = FULL)
    {o o' : Nat} (ho : Wd Rg o) (ho' : Wd Rg o') (he : Edge F o o') {b : Board}
    (hb : Ctx A m Rg F b) (h1 : men b (cells o) ≤ c) :
    ∃ b1, Re P T A (rest (cells o) F) b b1 ∧ men b1 (cells o') ≤ c := by
  by_cases h : ∃ q, q ∈ cells o ∧ q ∉ F ∧ (b q).isSome = true
  · obtain ⟨q, h2, h3, h4⟩ := h
    obtain ⟨b1, h5, h6, -⟩ := travel E hR hA ho ho' he hb h1 h2 h3
    exact ⟨b1, h5, h6⟩
  · refine ⟨b, Re.refl hb.mem, ?_⟩
    have h2 := men_next ho.org ho'.org he.1 b
    have h3 : men b (ov o o') = 0 := by
      simp only [men, List.countP_eq_zero]
      intro y hy hby
      have hy' := mem_ov.mp hy
      refine h ⟨y, hy'.1, fun hyF => ?_, hby⟩
      rcases he.2 with h | h
      · exact h y hyF hy'.1
      · exact h y hyF hy'.2
    have := E.hm
    have := E.h2
    omega

/-- A way over neighbouring windows of the region. -/
inductive Walk (ws : List Nat) (F : List Sq) : Nat → Nat → Prop
  | refl {o : Nat} : o ∈ ws → Walk ws F o o
  | step {o o' v : Nat} : o ∈ ws → Edge F o o' → Walk ws F o' v → Walk ws F o v

theorem Walk.head {ws : List Nat} {F : List Sq} {o v : Nat} (h : Walk ws F o v) : o ∈ ws := by
  cases h <;> assumption

theorem Walk.tail {ws : List Nat} {F : List Sq} {o v : Nat} (h : Walk ws F o v) : v ∈ ws := by
  induction h <;> assumption

theorem Walk.trans {ws : List Nat} {F : List Sq} {o u v : Nat} (h : Walk ws F o u)
    (h' : Walk ws F u v) : Walk ws F o v := by
  induction h with
  | refl _ => exact h'
  | step h1 h2 _ ih => exact .step h1 h2 (ih h')

/-- Carry a man along a way. -/
theorem carry (E : Env P T A c m) {Rg F : List Sq} (hR : Rg.Nodup) (hA : ∀ s, s ∈ Rg → A s = FULL)
    {ws : List Nat} (hwd : ∀ o, o ∈ ws → Wd Rg o) {o v : Nat} (w : Walk ws F o v) : ∀ {b : Board}, Ctx A m Rg F b → men b (cells o) ≤ c →
    ∀ {q : Sq}, q ∈ cells o → q ∉ F → (b q).isSome = true →
    ∃ b1, Re P T A (rest Rg F) b b1 ∧ men b1 (cells v) ≤ c ∧
      ∃ q1, q1 ∈ cells v ∧ q1 ∉ F ∧ ccod (b1 q1) q1 = ccod (b q) q := by
  induction w with
  | refl _ => intro b hb h1 q h2 h3 _; exact ⟨b, Re.refl hb.mem, h1, q, h2, h3, rfl⟩
  | step ho he w ih =>
    intro b hb h1 q h2 h3 h4
    obtain ⟨b1, r1, h5, q1, h6, h7, h8⟩ := travel E hR hA (hwd _ ho) (hwd _ w.head) he hb h1 h2 h3
    have r1 := r1.mono (W' := rest Rg F) fun s h =>
      mem_rest.mpr ⟨(hwd _ ho).sub s (mem_rest.mp h).1, (mem_rest.mp h).2⟩
    obtain ⟨b2, r2, h9, q2, h10, h11, h12⟩ :=
      ih (hb.re hR r1) h5 h6 h7 (ccod_isSome h8.symm h4)
    exact ⟨b2, r1.trans r2, h9, q2, h10, h11, h12.trans h8⟩

/-- Go to a man. -/
theorem fetch (E : Env P T A c m) {Rg F : List Sq} (hR : Rg.Nodup) (hA : ∀ s, s ∈ Rg → A s = FULL)
    {ws : List Nat} (hwd : ∀ o, o ∈ ws → Wd Rg o) {o v : Nat} (w : Walk ws F o v) : ∀ {b : Board}, Ctx A m Rg F b → men b (cells o) ≤ c →
    ∀ {q : Sq}, q ∈ cells v → q ∉ F →
    ∃ u b1, Re P T A (rest Rg F) b b1 ∧ men b1 (cells u) ≤ c ∧ q ∈ cells u ∧ b1 q = b q ∧
      Walk ws F o u := by
  induction w with
  | refl h => intro b hb h1 q h2 _; exact ⟨_, b, Re.refl hb.mem, h1, h2, rfl, .refl h⟩
  | @step o o' v ho he w ih =>
    intro b hb h1 q h2 h3
    by_cases hq : q ∈ cells o
    · exact ⟨o, b, Re.refl hb.mem, h1, hq, rfl, .refl ho⟩
    obtain ⟨b1, r1, h5⟩ := travel0 E hR hA (hwd _ ho) (hwd _ w.head) he hb h1
    have h6 : b1 q = b q := r1.off q fun h => hq (mem_rest.mp h).1
    have r1 := r1.mono (W' := rest Rg F) fun s h =>
      mem_rest.mpr ⟨(hwd _ ho).sub s (mem_rest.mp h).1, (mem_rest.mp h).2⟩
    obtain ⟨u, b2, r2, h7, h8, h9, w'⟩ := ih (hb.re hR r1) h5 h2 h3
    exact ⟨u, b2, r1.trans r2, h7, h8, h9.trans h6, .step ho he w'⟩

/-- All windows of the list are connected. -/
def Conn (F : List Sq) (ws : List Nat) : Prop := ∀ u v, u ∈ ws → v ∈ ws → Walk ws F u v

/-- Bring a man to a square of a window. -/
theorem bring (E : Env P T A c m) {Rg F : List Sq} (hR : Rg.Nodup) (hA : ∀ s, s ∈ Rg → A s = FULL)
    {ws : List Nat} (hwd : ∀ o, o ∈ ws → Wd Rg o) (hw : Conn F ws) (hcov : ∀ s, s ∈ Rg → ∃ o, o ∈ ws ∧ s ∈ cells o)
    {b : Board}
    (hb : Ctx A m Rg F b) {o : Nat} (ho : o ∈ ws) (h1 : men b (cells o) ≤ c)
    {q : Sq} (hq : q ∈ rest Rg F) (hbq : (b q).isSome = true) {w : Nat} (hww : w ∈ ws) {s : Sq}
    (hs : s ∈ cells w) (hsF : s ∉ F)
    (hd : (isB (b q) = true ∧ dk q = dk s) ∨ (isB (b q) = false ∧ ∀ t, t ∈ rest Rg F → isB (b t) = true → dk t = !dk s)) :
    ∃ b1, Re P T A (rest Rg F) b b1 ∧ men b1 (cells w) ≤ c ∧ ccod (b1 s) s = ccod (b q) q ∧
      (isB (b q) = true → dk q = dk s) := by
  obtain ⟨hqR, hqF⟩ := mem_rest.mp hq
  obtain ⟨v, hv, hqv⟩ := hcov q hqR
  obtain ⟨u, b1, r1, h2, h3, h4, w1⟩ := fetch E hR hA hwd (hw o v ho hv) hb h1 hqv hqF
  have w2 : Walk ws F u w := hw u w w1.tail hww
  obtain ⟨b2, r2, h5, q2, h6, h7, h8⟩ := carry E hR hA hwd w2 (hb.re hR r1) h2 h3 hqF (by rw [h4]; exact hbq)
  rw [h4] at h8
  have r12 := r1.trans r2
  have hb2 := hb.re hR r12
  have hWd : Wd Rg w := hwd w hww
  have hsw : swOK b2 s q2 ∧ (dk q2 = dk s ∨ isB (b2 q2) = false) := by
    obtain ⟨g1, g2, -⟩ := ccod_isB h8
    by_cases hB : isB (b q) = true
    · have : dk q = dk s := by
        rcases hd with h | h
        · exact h.2
        · rw [h.1] at hB; cases hB
      have h9 := g2 (g1.trans hB)
      exact ⟨.inl (by rw [h9, this]), .inl (h9.trans this)⟩
    · have hB' : isB (b2 q2) = false := by rw [g1]; simpa using hB
      by_cases hsb : isB (b2 s) = true
      · rcases hd with h | ⟨-, h⟩
        · rw [h.1] at hB; exact absurd rfl hB
        · exfalso
          have h10 : cg b (gBis (dk s)) (rest Rg F) = 0 := by
            rw [cg_zero]
            intro t ht
            rw [gBis_ccod]
            cases hx : isB (b t) with
            | false => rfl
            | true => rw [h t ht hx]; cases dk s <;> rfl
          rw [← r12.cg _ _ (nodup_rest hR) (fun _ h => h), cg_zero] at h10
          have := h10 s (mem_rest.mpr ⟨hWd.sub s hs, hsF⟩)
          rw [gBis_ccod, hsb] at this
          simp at this
      · exact ⟨.inr ⟨by simpa using hsb, hB'⟩, .inr hB'⟩
  have r3 : Re P T A (rest Rg F) b2 (sw b2 s q2) := Re.swap E hWd.org
    (fun t ht => hA t (hWd.sub t ht)) hb2.mem h5
    (fun e => Nat.le_trans (countP_sub _ (nodup_cells hWd.org) hWd.sub) (hb2.bis e)) hs h6
    (mem_rest.mpr ⟨hWd.sub s hs, hsF⟩) (mem_rest.mpr ⟨hWd.sub q2 h6, h7⟩) hsw.1
  refine ⟨sw b2 s q2, r12.trans r3, ?_, ?_, ?_⟩
  · have : men (sw b2 s q2) (cells w) = men b2 (cells w) := by
      rw [men_cg, men_cg]; exact cg_sw hsw.1 _ (nodup_cells hWd.org) hs h6
    rw [this]; exact h5
  · rw [sw_left, ← h8]; exact ccod_same (hsw.2.imp Eq.symm id)
  · intro hB
    rcases hd with h | h
    · exact h.2
    · rw [h.1] at hB; cases hB

end Chess.WonRegion
