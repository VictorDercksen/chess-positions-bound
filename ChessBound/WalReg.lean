import ChessBound.WalWin
import ChessBound.RegMain

/-!
# Neighbouring windows with walls
-/

namespace Chess.RegW
open Chess.Low Chess.Reg

variable {wl : Sq → Bool}

/-- All that the theorems need to know. -/
structure Env (wl : Sq → Bool) (P : Position → Prop) (T : Tm) (A : Abs) (c m : Nat) : Prop where
  hP : QC P
  hT : T.ok = true
  hA : safeT T A = true
  hc : HWw c m
  hm : c = m + 4
  h2 : 2 ≤ m
  hw : ∀ s, wl s = true → A s = 2 ∨ A s = 128

variable {P : Position → Prop} {T : Tm} {A : Abs} {c m : Nat}

theorem Env.c1 (E : Env wl P T A c m) : 1 ≤ c := by have := E.hm; omega

theorem Env.wall (E : Env wl P T A c m) {b : Board} (hb : Mem A b) {s : Sq} (hs : wl s = true) :
    okS (b s) = false := by
  have h := hb s
  rcases E.hw s hs with e | e <;> rw [e] at h <;> cases hp : b s with
  | none => rfl
  | some p =>
    obtain ⟨c, k⟩ := p
    rw [hp] at h
    cases c <;> cases k <;> first | rfl | (exfalso; revert h; decide)

theorem nodup_cw {o : Nat} (ho : Og wl o) : (cw wl o).Nodup := List.Pairwise.filter _ (Reg.nodup_cells ho.org)

theorem Og.cap {o : Nat} (h : Og wl o) {c : Nat} (hc : 1 ≤ c) :
    cap wl c o + (zo wl o).length = c ∧ (zo wl o).length ≤ 1 := by
  have := okZ_len1 h.z
  simp only [RegW.cap]; omega

/-- One exchange inside a window with few men. -/
theorem Re.swapW (E : Env wl P T A c m) {W : List Sq} {o : Nat} (ho : Og wl o)
    (hW : ∀ s, s ∈ cw wl o → A s = FULL) {b : Board} (hb : Mem A b) (h1 : men b (cw wl o) ≤ cap wl c o)
    (h2 : ∀ e, bis b e (cw wl o) ≤ m) {x y : Sq} (hx : x ∈ cw wl o) (hy : y ∈ cw wl o)
    (hx' : x ∈ W) (hy' : y ∈ W) (hs : swOK b x y) : Re P T A W b (sw b x y) := by
  refine ⟨win_sw E.hP E.hT E.hA E.c1 E.hc ho hW hb (fun s _ hs => E.wall hb hs) h1 h2
    hx hy hs, ?_, ?_, fun g l h3 h4 => cg_sw hs g h3 (h4 _ hx') (h4 _ hy')⟩
  · intro s
    rw [sw_tr]
    by_cases h3 : s = x
    · subst h3; rw [hW s hx, ← hW y hy]; simp only [tr, ite_true]; exact hb y
    · by_cases h4 : s = y
      · subst h4; rw [hW s hy, ← hW x hx]; simp only [tr, h3, ite_false, ite_true]; exact hb x
      · simp only [tr, h3, h4, ite_false]; exact hb s
  · intro s hs
    exact sw_off (fun e => hs (e ▸ hx')) (fun e => hs (e ▸ hy'))

/-! ## Two neighbouring windows -/

def sdw (wl : Sq → Bool) (o o' : Nat) : List Sq := (cw wl o).filter fun s => !(cw wl o').contains s
def ovw (wl : Sq → Bool) (o o' : Nat) : List Sq := (cw wl o).filter fun s => (cw wl o').contains s

/-- There is enough room for the way from the window `o` to `o'`. -/
def adjW (wl : Sq → Bool) (o o' : Nat) : Bool :=
  Nat.ble ((zo wl o').length + (sdw wl o' o).length) ((zo wl o).length + (sdw wl o o').length) &&
  Nat.ble ((zo wl o').length + (sdw wl o' o).length) 5 &&
  Nat.ble ((zo wl o').length + (sdw wl o' o).length) (3 + (sdw wl o o').countP fun s => dk s == true) &&
  Nat.ble ((zo wl o').length + (sdw wl o' o).length) (3 + (sdw wl o o').countP fun s => dk s == false) &&
  (ovw wl o o').any (fun s => dk s == true) && (ovw wl o o').any fun s => dk s == false

theorem adjW_num {o o' : Nat} (h : adjW wl o o' = true) :
    ((zo wl o').length + (sdw wl o' o).length ≤ (zo wl o).length + (sdw wl o o').length ∧
      (zo wl o').length + (sdw wl o' o).length ≤ 5) ∧
    ∀ e, (zo wl o').length + (sdw wl o' o).length ≤ 3 + (sdw wl o o').countP fun s => dk s == e := by
  simp only [adjW, Bool.and_eq_true, Nat.ble_eq] at h
  exact ⟨⟨h.1.1.1.1.1, h.1.1.1.1.2⟩, fun e => by cases e; exact h.1.1.2; exact h.1.1.1.2⟩

theorem mem_sdw {o o' : Nat} {s : Sq} : s ∈ sdw wl o o' ↔ s ∈ cw wl o ∧ s ∉ cw wl o' := by
  simp [sdw]
theorem mem_ovw {o o' : Nat} {s : Sq} : s ∈ ovw wl o o' ↔ s ∈ cw wl o ∧ s ∈ cw wl o' := by
  simp [ovw]

theorem cg_sdw (b : Board) (g : Nat → Bool) (o o' : Nat) :
    cg b g (cw wl o) = cg b g (ovw wl o o') + cg b g (sdw wl o o') := cg_split b g _ _

theorem ovw_perm {o o' : Nat} (ho : Og wl o) (ho' : Og wl o') : (ovw wl o' o).Perm (ovw wl o o') := by
  have h1 : (ovw wl o' o).Nodup := List.Pairwise.filter _ (nodup_cw ho')
  have h2 : (ovw wl o o').Nodup := List.Pairwise.filter _ (nodup_cw ho)
  rw [List.perm_ext_iff_of_nodup h1 h2]
  intro s; rw [mem_ovw, mem_ovw]; exact And.comm

/-- The men of the new window. -/
theorem men_nextW {o o' : Nat} (ho : Og wl o) (ho' : Og wl o') (b : Board) :
    men b (cw wl o') ≤ men b (ovw wl o o') + (sdw wl o' o).length := by
  rw [men_cg, men_cg, cg_sdw b _ o' o]
  have h1 : cg b gMan (ovw wl o' o) = cg b gMan (ovw wl o o') := (ovw_perm ho ho').countP_eq _
  have h2 : cg b gMan (sdw wl o' o) ≤ (sdw wl o' o).length := List.countP_le_length
  omega

/-- Few men in the next window, with the man on `q` left in its place. -/
theorem push (E : Env wl P T A c m) {o o' : Nat} (ho : Og wl o) (ho' : Og wl o')
    (ha : adjW wl o o' = true) {Rg F : List Sq} (hR : Rg.Nodup) (hc : ∀ s, s ∈ cw wl o → s ∈ Rg)
    (hc' : ∀ s, s ∈ cw wl o' → s ∈ Rg) (hW : ∀ s, s ∈ Rg → A s = FULL)
    (hF : (∀ f, f ∈ F → f ∉ cw wl o) ∨ (∀ f, f ∈ F → f ∉ cw wl o')) {q : Sq} (hq : q ∈ ovw wl o o') :
    ∀ (k : Nat) (b : Board), Mem A b → men b (cw wl o) ≤ cap wl c o → (∀ e, bis b e Rg ≤ m) →
      (∀ f, f ∈ F → f ∈ cw wl o → Fz b Rg F f) → (sdw wl o o').length ≤ men b (sdw wl o o') + k →
      ∃ b1, Re P T A (rest (cw wl o) F) b b1 ∧ men b1 (cw wl o') ≤ cap wl c o' ∧ b1 q = b q := by
  intro k
  induction k with
  | zero =>
    intro b hb h1 _ _ h4
    have h5 := men_nextW ho ho' b
    have h7 := adjW_num ha
    have h8 := ho.cap E.c1
    have h9 := ho'.cap E.c1
    have h10 := E.hm
    have h11 := E.h2
    have h6 := cg_sdw (wl := wl) b gMan o o'
    rw [← men_cg, ← men_cg, ← men_cg] at h6
    exact ⟨b, Re.refl hb, by omega, rfl⟩
  | succ k ih =>
    intro b hb h1 h2 h3 h4
    by_cases hdone : men b (cw wl o') ≤ cap wl c o'
    · exact ⟨b, Re.refl hb, hdone, rfl⟩
    have h2' : ∀ e, bis b e (cw wl o) ≤ m := by
      intro e
      refine Nat.le_trans ?_ (h2 e)
      exact countP_sub _ (nodup_cw ho) hc
    have hsdn : (sdw wl o o').Nodup := List.Pairwise.filter _ (nodup_cw ho)
    have hovn : (ovw wl o o').Nodup := List.Pairwise.filter _ (nodup_cw ho)
    have hnext := men_nextW ho ho' b
    have hnum := adjW_num ha
    have hcap := ho.cap E.c1
    have hcap' := ho'.cap E.c1
    have hsum := cg_sdw (wl := wl) b gMan o o'
    rw [← men_cg, ← men_cg, ← men_cg] at hsum
    have hovF : ∀ y, y ∈ ovw wl o o' → y ∉ F := by
      intro y hy hyF
      rw [mem_ovw] at hy
      rcases hF with h | h
      · exact h y hyF hy.1
      · exact h y hyF hy.2
    have hWc : ∀ s, s ∈ cw wl o → A s = FULL := fun s hs => hW s (hc s hs)
    -- one exchange that brings a man to an empty square of the strip
    have use : ∀ b', Re P T A (rest (cw wl o) F) b b' → b' q = b q → men b' (sdw wl o o') = men b (sdw wl o o') →
        ∀ s y, s ∈ sdw wl o o' → s ∉ F → b' s = none → y ∈ ovw wl o o' → y ≠ q → (b' y).isSome = true →
        swOK b' s y → ∃ b1, Re P T A (rest (cw wl o) F) b b1 ∧ men b1 (cw wl o') ≤ cap wl c o' ∧ b1 q = b q := by
      intro b' r hq' hm s y hs hsF hbs hy hyq hby hsw
      have hs' := mem_sdw.mp hs
      have hy' := mem_ovw.mp hy
      have hWl : ∀ s, s ∈ rest (cw wl o) F → s ∈ cw wl o := fun s h => (mem_rest.mp h).1
      have hWR : ∀ s, s ∈ rest (cw wl o) F → s ∈ Rg := fun s h => hc s (hWl s h)
      have r2 := Re.swapW E ho hWc r.mem
        (by rw [men_cg, r.cg _ _ (nodup_cw ho) hWl, ← men_cg]; exact h1)
        (fun e => by rw [bis_cg, r.cg _ _ (nodup_cw ho) hWl, ← bis_cg]; exact h2' e)
        hs'.1 hy'.1 (mem_rest.mpr ⟨hs'.1, hsF⟩) (mem_rest.mpr ⟨hy'.1, hovF y hy⟩) hsw
      have r3 := r.trans r2
      have hsq : s ≠ q := by rintro rfl; exact hs'.2 (mem_ovw.mp hq).2
      have hsy : s ≠ y := by rintro rfl; exact hs'.2 hy'.2
      have hnew : men (sw b' s y) (sdw wl o o') = men b' (sdw wl o o') + 1 := by
        refine countP_new hsdn hs ?_ ?_ ?_
        · simp [hbs]
        · rw [sw_left]; exact hby
        · intro t ht hts
          rw [sw_off hts]
          rintro rfl; exact (mem_sdw.mp ht).2 hy'.2
      obtain ⟨b1, r4, h5, h6⟩ := ih (sw b' s y) r2.mem
        (by rw [men_cg, r3.cg _ _ (nodup_cw ho) hWl, ← men_cg]; exact h1)
        (fun e => by rw [bis_cg, r3.cg _ _ hR hWR, ← bis_cg]; exact h2 e)
        (fun f hf hfo => Fz.re hf hR
          (fun s h => mem_rest.mpr ⟨hWR s h, (mem_rest.mp h).2⟩) r3 (h3 f hf hfo))
        (by rw [hnew, hm]; omega)
      refine ⟨b1, r3.trans r4, h5, ?_⟩
      rw [h6, sw_off (Ne.symm hsq) (Ne.symm hyq), hq']
    -- there is an empty square in the strip
    have hemp : ∃ s, s ∈ sdw wl o o' ∧ b s = none := by
      apply Classical.byContradiction
      intro h
      have : men b (sdw wl o o') = (sdw wl o o').length := by
        rw [men, List.countP_eq_length]
        intro s hs
        cases hbs : b s with
        | none => exact absurd ⟨s, hs, hbs⟩ h
        | some _ => rfl
      have h10 := E.hm
      have h11 := E.h2
      omega
    obtain ⟨s, hs, hbs⟩ := hemp
    have hs' := mem_sdw.mp hs
    by_cases hsF : s ∈ F
    · -- only bishops of one colour are left
      exfalso
      rcases h3 s hsF hs'.1 with ⟨-, h5⟩ | ⟨h5, -⟩
      · have hF' : ∀ f, f ∈ F → f ∉ cw wl o' := by
          rcases hF with h | h
          · exact absurd hs'.1 (h s hsF)
          · exact h
        have : men b (cw wl o') ≤ bis b (!dk s) Rg := by
          have h6 : men b (cw wl o') ≤ bis b (!dk s) (cw wl o') := by
            refine List.countP_mono_left fun t ht hbt => ?_
            have := h5 t (mem_rest.mpr ⟨hc' t ht, fun h => hF' t h ht⟩) hbt
            simp [this.1, this.2]
          refine Nat.le_trans h6 ?_
          exact countP_sub _ (nodup_cw ho') hc'
        have := h2 (!dk s)
        have := E.hm
        omega
      · rw [hbs] at h5; cases h5
    by_cases hA1 : ∃ y, y ∈ ovw wl o o' ∧ y ≠ q ∧ (b y).isSome = true ∧ (isB (b y) = false ∨ dk y = dk s)
    · obtain ⟨y, hy, hyq, hby, h5⟩ := hA1
      refine use b (Re.refl hb) rfl rfl s y hs hsF hbs hy hyq hby ?_
      rcases h5 with h5 | h5
      · exact .inr ⟨by rw [hbs]; rfl, h5⟩
      · exact .inl h5.symm
    have hB : ∀ y, y ∈ ovw wl o o' → y ≠ q → (b y).isSome = true → isB (b y) = true ∧ dk y = !dk s := by
      intro y hy hyq hby
      constructor
      · cases h : isB (b y) with
        | true => rfl
        | false => exact absurd ⟨y, hy, hyq, hby, .inl h⟩ hA1
      · have : dk y ≠ dk s := fun h => hA1 ⟨y, hy, hyq, hby, .inr h⟩
        revert this; cases dk y <;> cases dk s <;> simp
    by_cases hY : ∃ y, y ∈ ovw wl o o' ∧ y ≠ q ∧ (b y).isSome = true
    · obtain ⟨y, hy, hyq, hby⟩ := hY
      obtain ⟨hyB, hyd⟩ := hB y hy hyq hby
      by_cases hC : ∃ t, t ∈ sdw wl o o' ∧ t ∉ F ∧ dk t = !dk s ∧ isB (b t) = false
      · obtain ⟨t, ht, htF, htd, htB⟩ := hC
        have ht' := mem_sdw.mp ht
        cases hbt : b t with
        | none =>
          exact use b (Re.refl hb) rfl rfl t y ht htF hbt hy hyq hby (.inl (by rw [htd, hyd]))
        | some r =>
          -- the man on `t` goes to `s`, the bishop on `y` goes to `t`
          have hsw : swOK b s t := .inr ⟨by rw [hbs]; rfl, htB⟩
          have hWl : ∀ s, s ∈ rest (cw wl o) F → s ∈ cw wl o := fun s h => (mem_rest.mp h).1
          have r1 : Re P T A (rest (cw wl o) F) b (sw b s t) := Re.swapW E ho hWc hb h1 h2' hs'.1 ht'.1
            (mem_rest.mpr ⟨hs'.1, hsF⟩) (mem_rest.mpr ⟨ht'.1, htF⟩) hsw
          have hne : ∀ x, x ∈ ovw wl o o' → x ≠ s ∧ x ≠ t := fun x hx =>
            ⟨fun e => hs'.2 (e ▸ (mem_ovw.mp hx).2), fun e => ht'.2 (e ▸ (mem_ovw.mp hx).2)⟩
          have ey : sw b s t y = b y := sw_off (hne y hy).1 (hne y hy).2
          refine use (sw b s t) r1 (sw_off (hne q hq).1 (hne q hq).2) ?_ t y ht htF ?_ hy hyq ?_
            (.inl (by rw [htd, hyd]))
          · rw [men_cg, men_cg]; exact cg_sw hsw _ hsdn hs ht
          · rw [sw_right, hbs]
          · rw [ey]; exact hby
      · exfalso
        have hD : ∀ t, t ∈ sdw wl o o' → dk t = !dk s → isB (b t) = true := by
          intro t ht htd
          by_cases htF : t ∈ F
          · have hyr : y ∈ rest Rg F := mem_rest.mpr ⟨hc y (mem_ovw.mp hy).1, hovF y hy⟩
            rcases h3 t htF (mem_sdw.mp ht).1 with ⟨-, h5⟩ | ⟨-, h5 | h5⟩
            · have := (h5 y hyr hby).2
              rw [hyd, htd] at this
              revert this; cases dk s <;> simp
            · exact h5
            · have := h5 y hyr hyB
              rw [hyd, htd] at this
              revert this; cases dk s <;> simp
          · cases h : isB (b t) with
            | true => rfl
            | false => exact absurd ⟨t, ht, htF, htd, h⟩ hC
        have e1 : (sdw wl o o').countP (fun t => dk t == !dk s) ≤ bis b (!dk s) (sdw wl o o') := by
          refine List.countP_mono_left fun t ht h => ?_
          have h := beq_iff_eq.mp h
          simp [hD t ht h, h]
        have e2 : men b (ovw wl o o') ≤ bis b (!dk s) (ovw wl o o') + 1 := by
          refine countP_but_one (q := q) hovn fun t ht htq hbt => ?_
          have := hB t ht htq hbt
          simp [this.1, this.2]
        have e3 := cg_sdw (wl := wl) b (gBis (!dk s)) o o'
        rw [← bis_cg, ← bis_cg, ← bis_cg] at e3
        have e4 := h2' (!dk s)
        have e5 := E.hm
        have e6 := hnum.2 (!dk s)
        omega
    · exfalso
      have e2 : men b (ovw wl o o') ≤ (ovw wl o o').countP (fun _ => false) + 1 := by
        refine countP_but_one (q := q) hovn fun t ht htq hbt => ?_
        exact absurd ⟨t, ht, htq, hbt⟩ hY
      have e5 := E.hm
      have e6 := E.h2
      simp at e2
      omega


end Chess.RegW
