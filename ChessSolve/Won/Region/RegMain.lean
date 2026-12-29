import ChessSolve.Won.Region.RegTree

/-!
# The region theorem, main induction
-/

namespace Chess.WonRegion
open Chess.Low

variable {P : Position → Prop} {T : Tm} {A : Abs} {c m : Nat}

theorem cg_rest (b : Board) (g : Nat → Bool) (l F : List Sq) :
    cg b g l = cg b g (l.filter fun s => F.contains s) + cg b g (rest l F) := cg_split b g l _

theorem cg_congr {b b' : Board} {g : Nat → Bool} {l : List Sq} (h : ∀ s, s ∈ l → b s = b' s) :
    cg b g l = cg b' g l := by
  apply List.countP_congr
  intro s hs; rw [h s hs]

theorem rest_eq {b b' : Board} {Rg F : List Sq} (hF : ∀ f, f ∈ F → b f = b' f)
    (h : ∀ g, cg b g Rg = cg b' g Rg) (g : Nat → Bool) :
    cg b g (rest Rg F) = cg b' g (rest Rg F) := by
  have h1 := h g
  rw [cg_rest b g Rg F, cg_rest b' g Rg F, cg_congr (b := b) (b' := b')] at h1
  · omega
  · intro s hs; rw [List.mem_filter] at hs; exact hF s (by simpa using hs.2)

/-- The same man stands somewhere in the other board. -/
theorem find_same {b b' : Board} {l : List Sq} (h : ∀ g, cg b g l = cg b' g l) {q : Sq}
    (hq : q ∈ l) : ∃ q', q' ∈ l ∧ ccod (b' q') q' = ccod (b q) q := by
  have h1 : 0 < cg b (fun j => j == ccod (b q) q) l := by
    rw [cg, List.countP_pos_iff]; exact ⟨q, hq, by simp⟩
  rw [h, cg, List.countP_pos_iff] at h1
  obtain ⟨q', h2, h3⟩ := h1
  exact ⟨q', h2, by simpa using h3⟩

theorem Fz.more {b : Board} {Rg F : List Sq} {s f : Sq} (h : Fz b Rg F f) :
    Fz b Rg (s :: F) f := by
  have h1 : ∀ t, t ∈ rest Rg (s :: F) → t ∈ rest Rg F := by
    intro t ht
    rw [mem_rest] at ht ⊢
    exact ⟨ht.1, fun h => ht.2 (by simp [h])⟩
  rcases h with ⟨h2, h3⟩ | ⟨h2, h3 | h3⟩
  · exact .inl ⟨h2, fun t ht => h3 t (h1 t ht)⟩
  · exact .inr ⟨h2, .inl h3⟩
  · exact .inr ⟨h2, .inr fun t ht => h3 t (h1 t ht)⟩

/-- Two boards with the same men on the region, the same men on the frozen squares and the
same men outside, each with a window with few men. -/
structure Two (A : Abs) (c m : Nat) (Rg F : List Sq) (ws : List Nat) (b b' : Board) : Prop where
  x : Ctx A m Rg F b
  x' : Ctx A m Rg F b'
  sp : ∃ o, o ∈ ws ∧ men b (cells o) ≤ c
  sp' : ∃ o, o ∈ ws ∧ men b' (cells o) ≤ c
  fr : ∀ f, f ∈ F → b f = b' f
  off : ∀ s, s ∉ Rg → b s = b' s
  cg : ∀ g, cg b g Rg = cg b' g Rg

/-- One more square gets the same content in both boards. -/
theorem fill1 (E : Env P T A c m) {Rg F : List Sq} (hR : Rg.Nodup) (hA : ∀ s, s ∈ Rg → A s = FULL)
    {ws : List Nat} (hwd : ∀ o, o ∈ ws → Wd Rg o) (hw : Conn F ws)
    (hcov : ∀ s, s ∈ Rg → ∃ o, o ∈ ws ∧ s ∈ cells o) {w : Nat} (hww : w ∈ ws) {b b' : Board}
    (h : Two A c m Rg F ws b b') {s : Sq} (hs : s ∈ cells w) (hsF : s ∉ F) :
    ∃ b1 b1', Cn P T b b1 ∧ Cn P T b' b1' ∧ Two A c m Rg (s :: F) ws b1 b1' := by
  have hrest := rest_eq h.fr h.cg
  have hsR : s ∈ rest Rg F := mem_rest.mpr ⟨(hwd w hww).sub s hs, hsF⟩
  obtain ⟨o, ho, h1⟩ := h.sp
  obtain ⟨o', ho', h1'⟩ := h.sp'
  -- a man that may go to `s`
  have go : ∀ q, q ∈ rest Rg F → (b q).isSome = true →
      ((isB (b q) = true ∧ dk q = dk s) ∨
        (isB (b q) = false ∧ ∀ t, t ∈ rest Rg F → isB (b t) = true → dk t = !dk s)) →
      ∃ b1 b1', Cn P T b b1 ∧ Cn P T b' b1' ∧ Two A c m Rg (s :: F) ws b1 b1' := by
    intro q hq hbq hd
    obtain ⟨q', hq', he⟩ := find_same hrest hq
    obtain ⟨g1, g2, g3⟩ := ccod_isB he
    have hz : (∀ t, t ∈ rest Rg F → isB (b t) = true → dk t = !dk s) →
        ∀ t, t ∈ rest Rg F → isB (b' t) = true → dk t = !dk s := by
      intro h2 t ht hB
      obtain ⟨t', ht', he'⟩ := find_same (fun g => (hrest g).symm) ht
      obtain ⟨k1, k2, -⟩ := ccod_isB he'
      rw [← k2 (k1.trans hB)]
      exact h2 t' ht' (k1.trans hB)
    have hd' : (isB (b' q') = true ∧ dk q' = dk s) ∨
        (isB (b' q') = false ∧ ∀ t, t ∈ rest Rg F → isB (b' t) = true → dk t = !dk s) := by
      rcases hd with ⟨h2, h3⟩ | ⟨h2, h3⟩
      · exact .inl ⟨g1.trans h2, (g2 (g1.trans h2)).trans h3⟩
      · exact .inr ⟨g1.trans h2, hz h3⟩
    obtain ⟨b1, r1, k1, k2, -⟩ := bring E hR hA hwd hw hcov h.x ho h1 hq hbq hww hs hsF hd
    obtain ⟨b1', r1', k1', k2', -⟩ := bring E hR hA hwd hw hcov h.x' ho' h1' hq'
      (g3.trans hbq) hww hs hsF hd'
    have hRr : ∀ s, s ∈ rest Rg F → s ∈ Rg := fun s h => (mem_rest.mp h).1
    have es : b1 s = b1' s := ccod_inj (k2.trans (he.symm.trans k2'.symm))
    -- the new frozen square
    have hfz : ∀ b0 b1 : Board, Re P T A (rest Rg F) b0 b1 → ∀ q, (b0 q).isSome = true →
        ((isB (b0 q) = true ∧ dk q = dk s) ∨
          (isB (b0 q) = false ∧ ∀ t, t ∈ rest Rg F → isB (b0 t) = true → dk t = !dk s)) →
        ccod (b1 s) s = ccod (b0 q) q → Fz b1 Rg (s :: F) s := by
      intro b0 b1 r q hq hd he
      obtain ⟨k1, -, k3⟩ := ccod_isB he
      refine .inr ⟨k3.trans hq, ?_⟩
      rcases hd with hd | hd
      · exact .inl (k1.trans hd.1)
      · right
        have h10 : cg b0 (gBis (dk s)) (rest Rg F) = 0 := by
          rw [cg_zero]
          intro t ht
          rw [gBis_ccod]
          cases hx : isB (b0 t) with
          | false => rfl
          | true => rw [hd.2 t ht hx]; cases dk s <;> rfl
        rw [← r.cg _ _ (nodup_rest hR) (fun _ h => h), cg_zero] at h10
        intro t ht hB
        have ht' : t ∈ rest Rg F := by
          rw [mem_rest] at ht ⊢; exact ⟨ht.1, fun h => ht.2 (by simp [h])⟩
        have := h10 t ht'
        rw [gBis_ccod, hB] at this
        revert this; cases dk t <;> cases dk s <;> simp
    have c1 := h.x.re hR r1
    have c1' := h.x'.re hR r1'
    refine ⟨b1, b1', r1.cn, r1'.cn, ⟨⟨c1.mem, c1.bis, ?_⟩, ⟨c1'.mem, c1'.bis, ?_⟩, ⟨w, hww, k1⟩,
      ⟨w, hww, k1'⟩, ?_, ?_, ?_⟩⟩
    · intro f hf
      rcases List.mem_cons.mp hf with rfl | hf
      · exact hfz b b1 r1 q hbq hd k2
      · exact (c1.fz f hf).more
    · intro f hf
      rcases List.mem_cons.mp hf with rfl | hf
      · exact hfz b' b1' r1' q' (g3.trans hbq) hd' k2'
      · exact (c1'.fz f hf).more
    · intro f hf
      rcases List.mem_cons.mp hf with rfl | hf
      · exact es
      · have hn : f ∉ rest Rg F := fun h => (mem_rest.mp h).2 hf
        rw [r1.off f hn, r1'.off f hn, h.fr f hf]
    · intro t ht
      have hn : t ∉ rest Rg F := fun h => ht (hRr t h)
      rw [r1.off t hn, r1'.off t hn, h.off t ht]
    · intro g
      rw [r1.cg g Rg hR hRr, r1'.cg g Rg hR hRr, h.cg g]
  by_cases hA1 : ∃ q, q ∈ rest Rg F ∧ isB (b q) = true ∧ dk q = dk s
  · obtain ⟨q, hq, hB, hd⟩ := hA1
    refine go q hq ?_ (.inl ⟨hB, hd⟩)
    cases hx : b q with
    | none => rw [hx] at hB; cases hB
    | some _ => rfl
  have hA2 : ∀ t, t ∈ rest Rg F → isB (b t) = true → dk t = !dk s := by
    intro t ht hB
    have : dk t ≠ dk s := fun h => hA1 ⟨t, ht, hB, h⟩
    revert this; cases dk t <;> cases dk s <;> simp
  by_cases hA3 : ∃ q, q ∈ rest Rg F ∧ (b q).isSome = true ∧ isB (b q) = false
  · obtain ⟨q, hq, hbq, hB⟩ := hA3
    exact go q hq hbq (.inr ⟨hB, hA2⟩)
  -- the square stays empty in both boards
  have key : ∀ b0 : Board, (∀ g, cg b g (rest Rg F) = cg b0 g (rest Rg F)) →
      b0 s = none ∧ ∀ t, t ∈ rest Rg F → (b0 t).isSome = true → isB (b0 t) = true ∧ dk t = !dk s := by
    intro b0 h0
    have k : ∀ t, t ∈ rest Rg F → (b0 t).isSome = true → isB (b0 t) = true ∧ dk t = !dk s := by
      intro t ht hbt
      obtain ⟨t', ht', he⟩ := find_same (fun g => (h0 g).symm) ht
      obtain ⟨k1, k2, k3⟩ := ccod_isB he
      have hB : isB (b t') = true := by
        cases hx : isB (b t') with
        | true => rfl
        | false => exact absurd ⟨t', ht', k3.trans hbt, hx⟩ hA3
      exact ⟨k1.symm.trans hB, by rw [← k2 hB]; exact hA2 t' ht' hB⟩
    refine ⟨?_, k⟩
    cases hx : b0 s with
    | none => rfl
    | some _ =>
      have := (k s hsR (by rw [hx]; rfl)).2
      revert this; cases dk s <;> simp
  have k1 := key b fun _ => rfl
  have k1' := key b' hrest
  have hm' : ∀ t, t ∈ rest Rg (s :: F) → t ∈ rest Rg F := by
    intro t ht
    rw [mem_rest] at ht ⊢; exact ⟨ht.1, fun h => ht.2 (by simp [h])⟩
  refine ⟨b, b', Cn.rfl, Cn.rfl, ⟨⟨h.x.mem, h.x.bis, ?_⟩, ⟨h.x'.mem, h.x'.bis, ?_⟩, h.sp, h.sp', ?_,
    h.off, h.cg⟩⟩
  · intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact .inl ⟨k1.1, fun t ht => k1.2 t (hm' t ht)⟩
    · exact (h.x.fz f hf).more
  · intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact .inl ⟨k1'.1, fun t ht => k1'.2 t (hm' t ht)⟩
    · exact (h.x'.fz f hf).more
  · intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · rw [k1.1, k1'.1]
    · exact h.fr f hf

theorem fill (E : Env P T A c m) {Rg : List Sq} (hR : Rg.Nodup) (hA : ∀ s, s ∈ Rg → A s = FULL)
    {ws : List Nat} (hwd : ∀ o, o ∈ ws → Wd Rg o)
    (hcov : ∀ s, s ∈ Rg → ∃ o, o ∈ ws ∧ s ∈ cells o) {w : Nat} (hww : w ∈ ws) {T0 : List Sq}
    (hT0 : ∀ s, s ∈ T0 → s ∈ cells w) (hw : ∀ F, (∀ f, f ∈ F → f ∈ T0) → Conn F ws) :
    ∀ (l F : List Sq), l.Nodup → (∀ s, s ∈ l → s ∈ T0 ∧ s ∉ F) → (∀ s, s ∈ F → s ∈ T0) →
      ∀ b b', Two A c m Rg F ws b b' → ∃ F' b1 b1', (∀ s, s ∈ F' ↔ s ∈ F ∨ s ∈ l) ∧
        Cn P T b b1 ∧ Cn P T b' b1' ∧ Two A c m Rg F' ws b1 b1'
  | [], F, _, _, _, b, b', h => ⟨F, b, b', by simp, Cn.rfl, Cn.rfl, h⟩
  | s :: l, F, hl, h1, h2, b, b', h => by
    rw [List.nodup_cons] at hl
    have hs := h1 s (by simp)
    obtain ⟨b1, b1', c1, c1', h3⟩ := fill1 E hR hA hwd (hw F h2) hcov hww h (hT0 s hs.1) hs.2
    obtain ⟨F', b2, b2', h4, c2, c2', h5⟩ := fill E hR hA hwd hcov hww hT0 hw l (s :: F) hl.2
      (fun t ht => ⟨(h1 t (by simp [ht])).1, fun h => by
        rcases List.mem_cons.mp h with rfl | h
        · exact hl.1 ht
        · exact (h1 t (by simp [ht])).2 h⟩)
      (fun t ht => by
        rcases List.mem_cons.mp ht with rfl | ht
        · exact hs.1
        · exact h2 t ht) b1 b1' h3
    refine ⟨F', b2, b2', fun t => ?_, c1.trans c2, c1'.trans c2', h5⟩
    rw [h4, List.mem_cons, List.mem_cons]
    constructor
    · rintro ((h | h) | h)
      · exact .inr (.inl h)
      · exact .inl h
      · exact .inr (.inr h)
    · rintro (h | h | h)
      · exact .inl (.inr h)
      · exact .inl (.inl h)
      · exact .inr h

/-! ## Trees of windows -/

/-- A window, its neighbour among the windows after it, and the squares that it adds. -/
abbrev Node := Nat × Nat × List Sq

def reg : List Node → List Sq
  | [] => []
  | (_, _, S) :: ns => S ++ reg ns

def wins (ns : List Node) : List Nat := ns.map (·.1)

def orgB (o : Nat) : Bool := o % 8 ≤ 4 && o / 8 ≤ 4

def okN : List Node → Bool
  | [] => false
  | (o, p, S) :: ns => orgB o && match ns with
    | [] => S == cells o
    | _ :: _ => okN ns && (wins ns).contains p && adjOK o p && adjOK p o &&
      ((S == [] && (cells o).all (reg ns).contains) ||
        (S == sd o p && S.all fun s => !(reg ns).contains s))

theorem orgB_sound {o : Nat} (h : orgB o = true) : org o := by
  simpa [orgB, org] using h

structure Tree (ns : List Node) : Prop where
  nodup : (reg ns).Nodup
  wd : ∀ o, o ∈ wins ns → Wd (reg ns) o
  cov : ∀ s, s ∈ reg ns → ∃ o, o ∈ wins ns ∧ s ∈ cells o
  conn : ∀ F, (∀ f, f ∈ F → f ∉ reg ns) → Conn F (wins ns)

theorem Walk.mono {ws ws' : List Nat} {F : List Sq} (h : ∀ o, o ∈ ws → o ∈ ws') {u v : Nat}
    (w : Walk ws F u v) : Walk ws' F u v := by
  induction w with
  | refl h1 => exact .refl (h _ h1)
  | step h1 h2 _ ih => exact .step (h _ h1) h2 ih

/-- One more window. -/
theorem conn_cons {ns : List Node} (hT : Tree ns) {o p : Nat} (hp : p ∈ wins ns)
    (h1 : adjOK o p = true) (h2 : adjOK p o = true) {F : List Sq}
    (hF : ∀ f, f ∈ F → f ∉ reg ns) : Conn F (o :: wins ns) := by
  have hc := hT.conn F hF
  have hpF : ∀ f, f ∈ F → f ∉ cells p := fun f hf h => hF f hf ((hT.wd p hp).sub f h)
  have up : ∀ u v, u ∈ wins ns → v ∈ wins ns → Walk (o :: wins ns) F u v := fun u v hu hv =>
    (hc u v hu hv).mono fun x hx => by simp [hx]
  have e1 : Walk (o :: wins ns) F o p :=
    .step (by simp) ⟨h1, .inr hpF⟩ (.refl (by simp [hp]))
  have e2 : Walk (o :: wins ns) F p o :=
    .step (by simp [hp]) ⟨h2, .inl hpF⟩ (.refl (by simp))
  intro u v hu hv
  rcases List.mem_cons.mp hu with h3 | h3 <;> rcases List.mem_cons.mp hv with h4 | h4
  · rw [h3, h4]; exact .refl (by simp)
  · rw [h3]; exact e1.trans (up p v hp h4)
  · rw [h4]; exact (up u p h3 hp).trans e2
  · exact up u v h3 h4

theorem nodup_sd {o p : Nat} (ho : org o) : (sd o p).Nodup :=
  List.Pairwise.filter _ (nodup_cells ho)

theorem okN_tree : ∀ {ns : List Node}, okN ns = true → Tree ns
  | [], h => by cases h
  | [(o, p, S)], h => by
    simp only [okN, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨h1, rfl⟩ := h
    have ho := orgB_sound h1
    refine ⟨by simpa [reg] using nodup_cells ho, ?_, ?_, ?_⟩
    · intro o' h'
      simp only [wins, List.map_cons, List.map_nil, List.mem_singleton] at h'
      subst h'; exact ⟨ho, fun s hs => by simpa [reg] using hs⟩
    · intro s hs; exact ⟨o, by simp [wins], by simpa [reg] using hs⟩
    · intro F _ u v hu hv
      simp only [wins, List.map_cons, List.map_nil, List.mem_singleton] at hu hv
      subst hu; subst hv; exact .refl (by simp [wins])
  | (o, p, S) :: n :: ns, h => by
    rw [okN] at h
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨h0, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    have hT := okN_tree h1
    have ho := orgB_sound h0
    have hp : p ∈ wins (n :: ns) := by simpa using h2
    have hS : S.Nodup ∧ (∀ s, s ∈ S → s ∈ cells o ∧ s ∉ reg (n :: ns)) ∧
        ∀ s, s ∈ cells o → s ∈ S ∨ s ∈ reg (n :: ns) := by
      rcases h5 with ⟨rfl, h6⟩ | ⟨rfl, h6⟩
      · refine ⟨by simp, by simp, fun s hs => .inr ?_⟩
        have := List.all_eq_true.mp h6 s hs
        simpa using this
      · refine ⟨nodup_sd ho, fun s hs => ⟨(mem_sd.mp hs).1, ?_⟩, fun s hs => ?_⟩
        · have := List.all_eq_true.mp h6 s hs
          simpa using this
        · by_cases h7 : s ∈ cells p
          · exact .inr ((hT.wd p hp).sub s h7)
          · exact .inl (mem_sd.mpr ⟨hs, h7⟩)
    refine ⟨?_, ?_, ?_, ?_⟩
    · show (S ++ reg (n :: ns)).Nodup
      rw [List.nodup_append]
      exact ⟨hS.1, hT.nodup, fun a ha b hb e => (hS.2.1 a ha).2 (e ▸ hb)⟩
    · intro o' h'
      rcases List.mem_cons.mp (show o' ∈ o :: wins (n :: ns) from h') with rfl | h'
      · exact ⟨ho, fun s hs => List.mem_append.mpr (hS.2.2 s hs)⟩
      · exact ⟨(hT.wd o' h').org, fun s hs => List.mem_append.mpr (.inr ((hT.wd o' h').sub s hs))⟩
    · intro s hs
      rcases List.mem_append.mp (show s ∈ S ++ reg (n :: ns) from hs) with hs | hs
      · exact ⟨o, by simp [wins], (hS.2.1 s hs).1⟩
      · obtain ⟨o', h6, h7⟩ := hT.cov s hs
        exact ⟨o', List.mem_cons_of_mem _ h6, h7⟩
    · intro F hF
      exact conn_cons hT hp h3 h4 fun f hf h => hF f hf (List.mem_append.mpr (.inr h))

/-- Boards that differ on one window with few men. -/
theorem one_win (E : Env P T A c m) {o : Nat} (ho : org o) (hA : ∀ s, s ∈ cells o → A s = FULL) :
    ∀ (l : List Sq), l.Nodup → (∀ s, s ∈ l → s ∈ cells o) → ∀ b b', Mem A b → Mem A b' →
      men b (cells o) ≤ c → men b' (cells o) ≤ c → (∀ e, bis b e (cells o) ≤ m) →
      (∀ e, bis b' e (cells o) ≤ m) → (∀ s, s ∉ l → b s = b' s) → (∀ g, cg b g l = cg b' g l) →
      Cn P T b b'
  | [], _, _, b, b', _, _, _, _, _, _, h, _ => by
    have : b = b' := funext fun s => h s (by simp)
    rw [this]; exact Cn.rfl
  | s :: l, hl, hs, b, b', hb, hb', h1, h1', h2, h2', h3, h4 => by
    have hl' := List.nodup_cons.mp hl
    -- after equal contents on `s` go on with the other squares
    have fin : ∀ b b', Mem A b → Mem A b' →
        men b (cells o) ≤ c → men b' (cells o) ≤ c → (∀ e, bis b e (cells o) ≤ m) →
        (∀ e, bis b' e (cells o) ≤ m) → (∀ t, t ∉ s :: l → b t = b' t) →
        (∀ g, cg b g (s :: l) = cg b' g (s :: l)) → b s = b' s → Cn P T b b' := by
      intro b b' hb hb' h1 h1' h2 h2' h3 h4 e
      refine one_win E ho hA l hl'.2 (fun t ht => hs t (by simp [ht])) b b' hb hb' h1 h1' h2 h2'
        (fun t ht => ?_) fun g => ?_
      · by_cases hts : t = s
        · subst hts; exact e
        · exact h3 t (by simp [hts, ht])
      · have := h4 g
        simp only [cg, List.countP_cons, e] at this
        simp only [cg]; omega
    -- an exchange in the first board
    have ex : ∀ b b', Mem A b → Mem A b' →
        men b (cells o) ≤ c → men b' (cells o) ≤ c → (∀ e, bis b e (cells o) ≤ m) →
        (∀ e, bis b' e (cells o) ≤ m) → (∀ t, t ∉ s :: l → b t = b' t) →
        (∀ g, cg b g (s :: l) = cg b' g (s :: l)) → isB (b' s) = true ∨ isB (b s) = false →
        Cn P T b b' := by
      intro b b' hb hb' h1 h1' h2 h2' h3 h4 hB
      obtain ⟨q, hq, he⟩ := find_same (fun g => (h4 g).symm) (q := s) (by simp)
      obtain ⟨k1, k2, -⟩ := ccod_isB he
      have hsw : swOK b s q := by
        cases hx : isB (b' s) with
        | true => exact .inl (k2 (k1.trans hx)).symm
        | false => exact .inr ⟨hB.resolve_left (by rw [hx]; simp), k1.trans hx⟩
      have hqo := hs q hq
      have hso := hs s (by simp)
      have r := Re.swap E ho hA hb h1 h2 hso hqo (W := s :: l) (by simp) hq hsw
      refine r.cn.trans (fin (sw b s q) b' r.mem hb' ?_ h1' ?_ h2' ?_ ?_ ?_)
      · rw [men_cg, r.cg _ _ (nodup_cells ho) hs, ← men_cg]; exact h1
      · intro e; rw [bis_cg, r.cg _ _ (nodup_cells ho) hs, ← bis_cg]; exact h2 e
      · intro t ht; rw [r.off t ht, h3 t ht]
      · intro g; rw [r.cg g _ hl fun _ h => h, h4 g]
      · rw [sw_left]; exact ccod_eq he
    cases hx : isB (b s) with
    | false => exact ex b b' hb hb' h1 h1' h2 h2' h3 h4 (.inr hx)
    | true =>
      exact (ex b' b hb' hb h1' h1 h2' h2 (fun t ht => (h3 t ht).symm) (fun g => (h4 g).symm)
        (.inl hx)).symm

/-- **Region theorem.** -/
theorem region (E : Env P T A c m) : ∀ {ns : List Node}, okN ns = true →
    (∀ s, s ∈ reg ns → A s = FULL) → ∀ {b b' : Board}, Two A c m (reg ns) [] (wins ns) b b' →
    Cn P T b b'
  | [], h, _, _, _, _ => by cases h
  | [(o, p, S)], h, hA, b, b', h2 => by
    simp only [okN, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨h1, rfl⟩ := h
    have ho := orgB_sound h1
    have hr : reg [(o, p, cells o)] = cells o := by simp [reg]
    rw [hr] at hA h2
    obtain ⟨o1, h3, h4⟩ := h2.sp
    obtain ⟨o2, h5, h6⟩ := h2.sp'
    simp only [wins, List.map_cons, List.map_nil, List.mem_singleton] at h3 h5
    subst h3; subst h5
    exact one_win E ho hA (cells o2) (nodup_cells ho) (fun _ h => h) b b' h2.x.mem h2.x'.mem h4 h6
      h2.x.bis h2.x'.bis h2.off h2.cg
  | (o, p, S) :: n :: ns, h, hA, b, b', h2 => by
    have hT := okN_tree h
    rw [okN] at h
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨h0, ⟨⟨⟨h1, h2'⟩, h3⟩, h4⟩, h5⟩ := h
    have hT' := okN_tree h1
    have ho := orgB_sound h0
    have hp : p ∈ wins (n :: ns) := by simpa using h2'
    have hS : S.Nodup ∧ ∀ s, s ∈ S → s ∈ cells o ∧ s ∉ reg (n :: ns) := by
      rcases h5 with ⟨rfl, h6⟩ | ⟨rfl, h6⟩
      · exact ⟨by simp, by simp⟩
      · refine ⟨nodup_sd ho, fun s hs => ⟨(mem_sd.mp hs).1, ?_⟩⟩
        have := List.all_eq_true.mp h6 s hs
        simpa using this
    have how : o ∈ wins ((o, p, S) :: n :: ns) := by simp [wins]
    have hmem : ∀ s, s ∈ reg ((o, p, S) :: n :: ns) ↔ s ∈ S ∨ s ∈ reg (n :: ns) :=
      fun s => List.mem_append
    obtain ⟨F, b1, b1', hF, c1, c1', k⟩ := fill E hT.nodup hA hT.wd hT.cov how
      (fun s hs => (hS.2 s hs).1)
      (fun F hF => conn_cons hT' hp h3 h4 fun f hf => (hS.2 f (hF f hf)).2)
      S [] hS.1 (fun s hs => ⟨hs, by simp⟩) (by simp) b b' h2
    have hF : ∀ s, s ∈ F ↔ s ∈ S := fun s => by rw [hF]; simp
    have hA' : ∀ s, s ∈ reg (n :: ns) → A s = FULL := fun s hs => hA s ((hmem s).mpr (.inr hs))
    -- a window of the smaller region gets few men
    have last : ∀ b0 : Board, Ctx A m (reg ((o, p, S) :: n :: ns)) F b0 →
        (∃ u, u ∈ wins ((o, p, S) :: n :: ns) ∧ men b0 (cells u) ≤ c) →
        ∃ b2, Re P T A (reg (n :: ns)) b0 b2 ∧ ∃ u, u ∈ wins (n :: ns) ∧ men b2 (cells u) ≤ c := by
      rintro b0 hb0 ⟨u, hu, hs⟩
      rcases List.mem_cons.mp (show u ∈ o :: wins (n :: ns) from hu) with rfl | hu
      · obtain ⟨b2, r, h6⟩ := travel0 E hT.nodup hA (hT.wd u how)
          (hT.wd p (List.mem_cons_of_mem _ hp)) ⟨h3, .inr fun f hf h =>
            (hS.2 f ((hF f).mp hf)).2 ((hT'.wd p hp).sub f h)⟩ hb0 hs
        refine ⟨b2, r.mono fun s hs => ?_, p, hp, h6⟩
        obtain ⟨h7, h8⟩ := mem_rest.mp hs
        rcases (hmem s).mp ((hT.wd u how).sub s h7) with h | h
        · exact absurd ((hF s).mpr h) h8
        · exact h
      · exact ⟨b0, Re.refl hb0.mem, u, hu, hs⟩
    obtain ⟨b2, r2, s2⟩ := last b1 k.x k.sp
    obtain ⟨b2', r2', s2'⟩ := last b1' k.x' k.sp'
    have hd : ∀ s, s ∈ S → s ∉ reg (n :: ns) := fun s hs => (hS.2 s hs).2
    have hbis : ∀ b0 b2 : Board, (∀ e, bis b0 e (reg ((o, p, S) :: n :: ns)) ≤ m) →
        Re P T A (reg (n :: ns)) b0 b2 → ∀ e, bis b2 e (reg (n :: ns)) ≤ m := by
      intro b0 b2 h r e
      rw [bis_cg, r.cg _ _ hT'.nodup fun _ h => h, ← bis_cg]
      exact Nat.le_trans (countP_sub _ hT'.nodup fun s hs => (hmem s).mpr (.inr hs)) (h e)
    have fin : Cn P T b2 b2' := by
      refine region E h1 hA' ⟨⟨r2.mem, hbis _ _ k.x.bis r2, by simp⟩,
        ⟨r2'.mem, hbis _ _ k.x'.bis r2', by simp⟩, s2, s2', by simp, ?_, ?_⟩
      · intro s hs
        rw [r2.off s hs, r2'.off s hs]
        by_cases h6 : s ∈ S
        · exact k.fr s ((hF s).mpr h6)
        · exact k.off s fun h => ((hmem s).mp h).elim h6 hs
      · intro g
        rw [r2.cg g _ hT'.nodup fun _ h => h, r2'.cg g _ hT'.nodup fun _ h => h]
        have h7 := k.cg g
        have h8 : ∀ b0 : Board, cg b0 g (reg ((o, p, S) :: n :: ns)) =
            cg b0 g S + cg b0 g (reg (n :: ns)) := fun b0 => List.countP_append
        rw [h8, h8, cg_congr (b := b1) (b' := b1') fun s hs => k.fr s ((hF s).mpr hs)] at h7
        omega
    exact c1.trans (r2.cn.trans (fin.trans (r2'.cn.symm.trans c1'.symm)))

end Chess.WonRegion
