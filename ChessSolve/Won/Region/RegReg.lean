import ChessSolve.Won.Region.RegWin

/-!
# Regions

A region is a union of 4x4 windows. Each window after the first is a neighbour of an earlier
one and adds no square or a full strip of four squares. All boards with the same men on the
region are connected, if some window has few men.
-/

namespace Chess.WonRegion
open Chess.Low

/-- The number of a content together with the colour of the square of a bishop. -/
def ccod (p : Option Piece) (s : Sq) : Nat := cod p + if isB p && !dk s then 16 else 0

/-- The number of squares of `l` with a content in `g`. -/
def cg (b : Board) (g : Nat → Bool) (l : List Sq) : Nat := l.countP fun s => g (ccod (b s) s)

theorem cod_lt (p : Option Piece) : cod p < 13 := by
  rcases p with _ | ⟨c, k⟩
  · decide
  · cases c <;> cases k <;> decide

theorem ccod_inj {p q : Option Piece} {s : Sq} (h : ccod p s = ccod q s) : p = q := by
  have h1 := cod_lt p
  have h2 := cod_lt q
  apply cod_inj
  simp only [ccod] at h
  split at h <;> split at h <;> omega

def gMan (j : Nat) : Bool := j != 0
def gBis (e : Bool) (j : Nat) : Bool := if e then j == 3 || j == 9 else j == 19 || j == 25

theorem gMan_ccod (p : Option Piece) (s : Sq) : gMan (ccod p s) = p.isSome := by
  rcases p with _ | ⟨c, k⟩
  · simp [ccod, gMan, isB, cod]
  · cases c <;> cases k <;> cases h : dk s <;> simp [ccod, gMan, isB, cod, h]

theorem gBis_ccod (p : Option Piece) (s : Sq) (e : Bool) :
    gBis e (ccod p s) = (isB p && dk s == e) := by
  rcases p with _ | ⟨c, k⟩
  · cases e <;> simp [ccod, gBis, isB, cod]
  · cases c <;> cases k <;> cases h : dk s <;> cases e <;> simp [ccod, gBis, isB, cod, h]

theorem men_cg (b : Board) (l : List Sq) : men b l = cg b gMan l := by
  simp only [men, cg, gMan_ccod]

theorem bis_cg (b : Board) (e : Bool) (l : List Sq) : bis b e l = cg b (gBis e) l := by
  simp only [bis, cg, gBis_ccod]

theorem ccod_same {p : Option Piece} {s t : Sq} (h : dk s = dk t ∨ isB p = false) :
    ccod p s = ccod p t := by
  rcases h with h | h <;> simp [ccod, h]

theorem ccod_isB {p q : Option Piece} {s t : Sq} (h : ccod p s = ccod q t) :
    isB p = isB q ∧ (isB p = true → dk s = dk t) ∧ p.isSome = q.isSome := by
  refine ⟨?_, ?_, ?_⟩
  · have h1 := gBis_ccod p s true
    have h2 := gBis_ccod p s false
    rw [h, gBis_ccod] at h1 h2
    revert h1 h2
    cases isB p <;> cases isB q <;> cases dk s <;> cases dk t <;> simp
  · intro hp
    have h1 := gBis_ccod p s true
    rw [h, gBis_ccod, hp] at h1
    have h2 := gBis_ccod p s false
    rw [h, gBis_ccod, hp] at h2
    revert h1 h2
    cases isB q <;> cases dk s <;> cases dk t <;> simp
  · rw [← gMan_ccod p s, h, gMan_ccod]

theorem ccod_eq {p q : Option Piece} {s t : Sq} (h : ccod p s = ccod q t) : p = q := by
  obtain ⟨h1, h2, -⟩ := ccod_isB h
  cases hb : isB p with
  | false =>
    rw [ccod_same (t := t) (.inr hb)] at h
    exact ccod_inj h
  | true =>
    rw [ccod_same (t := t) (.inl (h2 hb))] at h
    exact ccod_inj h

/-! ## Exchange of two squares keeps the numbers -/

def tr (x y : Sq) (s : Sq) : Sq := if s = x then y else if s = y then x else s

theorem tr_tr (x y s : Sq) : tr x y (tr x y s) = s := by
  simp only [tr]
  by_cases h1 : s = x
  · subst h1
    by_cases h2 : y = s
    · simp [h2]
    · simp [h2]
  · by_cases h2 : s = y
    · subst h2; simp
    · simp [h1, h2]

theorem sw_tr (b : Board) (x y s : Sq) : sw b x y s = b (tr x y s) := by
  simp only [sw, tr]; split
  · rfl
  · split <;> rfl

theorem tr_perm {l : List Sq} (hl : l.Nodup) {x y : Sq} (hx : x ∈ l) (hy : y ∈ l) :
    (l.map (tr x y)).Perm l := by
  have h1 : (l.map (tr x y)).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    refine List.Pairwise.imp ?_ hl
    intro a b hab e
    apply hab
    rw [← tr_tr x y a, e, tr_tr]
  rw [List.perm_ext_iff_of_nodup h1 hl]
  have h2 : ∀ s, s ∈ l → tr x y s ∈ l := by
    intro s hs; simp only [tr]; split
    · exact hy
    · split
      · exact hx
      · exact hs
  intro s
  rw [List.mem_map]
  constructor
  · rintro ⟨t, ht, rfl⟩; exact h2 t ht
  · intro hs; exact ⟨_, h2 s hs, tr_tr x y s⟩

theorem cg_sw {b : Board} {x y : Sq} (hs : swOK b x y) (g : Nat → Bool) {l : List Sq}
    (hl : l.Nodup) (hx : x ∈ l) (hy : y ∈ l) : cg (sw b x y) g l = cg b g l := by
  have e : ∀ s, ccod (sw b x y s) s = ccod (b (tr x y s)) (tr x y s) := by
    intro s
    rw [sw_tr]
    apply ccod_same
    simp only [tr]
    rcases hs with hs | ⟨h1, h2⟩
    · left; split
      · subst_vars; exact hs
      · split
        · subst_vars; exact hs.symm
        · rfl
    · split
      · exact .inr h2
      · split
        · exact .inr h1
        · exact .inl rfl
  simp only [cg, e]
  have := List.countP_map (f := tr x y) (p := fun s => g (ccod (b s) s)) (l := l)
  simp only [Function.comp_def] at this
  rw [← this]
  exact (tr_perm hl hx hy).countP_eq _

theorem sw_left (b : Board) (x y : Sq) : sw b x y x = b y := by simp [sw]
theorem sw_right (b : Board) (x y : Sq) : sw b x y y = b x := by
  simp only [sw]; split
  · subst_vars; rfl
  · simp
theorem sw_off {b : Board} {x y s : Sq} (h1 : s ≠ x) (h2 : s ≠ y) : sw b x y s = b s := by
  simp [sw, h1, h2]

/-- All that the theorems need to know. -/
structure Env (P : Position → Prop) (T : Tm) (A : Abs) (c m : Nat) : Prop where
  hP : QC P
  hT : T.ok = true
  hA : safeT T A = true
  hc : HW c m
  hm : c = m + 3
  h2 : 2 ≤ m

/-- `b1` is reached from `b` by moves on the squares of `W`. -/
structure Re (P : Position → Prop) (T : Tm) (A : Abs) (W : List Sq) (b b1 : Board) : Prop where
  cn : Cn P T b b1
  mem : Mem A b1
  off : ∀ s, s ∉ W → b1 s = b s
  cg : ∀ g l, l.Nodup → (∀ s, s ∈ W → s ∈ l) → cg b1 g l = cg b g l

variable {P : Position → Prop} {T : Tm} {A : Abs} {c m : Nat}

theorem Re.refl {W b} (h : Mem A b) : Re P T A W b b := ⟨Cn.rfl, h, fun _ _ => rfl, fun _ _ _ _ => rfl⟩

theorem Re.trans {W b b1 b2} (h : Re P T A W b b1) (h' : Re P T A W b1 b2) : Re P T A W b b2 :=
  ⟨h.cn.trans h'.cn, h'.mem, fun s hs => (h'.off s hs).trans (h.off s hs),
    fun g l h1 h2 => (h'.cg g l h1 h2).trans (h.cg g l h1 h2)⟩

theorem Re.mono {W W' b b1} (h : Re P T A W b b1) (hW : ∀ s, s ∈ W → s ∈ W') :
    Re P T A W' b b1 :=
  ⟨h.cn, h.mem, fun s hs => h.off s fun h => hs (hW s h),
    fun g l h1 h2 => h.cg g l h1 fun s hs => h2 s (hW s hs)⟩

theorem nodup_cells {o : Nat} (ho : org o) : (cells o).Nodup := by
  rw [cells, List.Nodup, List.pairwise_map]
  refine List.Pairwise.imp_of_mem ?_ List.nodup_range
  intro a b ha hb hab e
  exact hab (cell_inj ho (List.mem_range.mp ha) (List.mem_range.mp hb) e)

/-- One exchange inside a window with few men. -/
theorem Re.swap (E : Env P T A c m) {W : List Sq} {o : Nat} (ho : org o)
    (hW : ∀ s, s ∈ cells o → A s = FULL) {b : Board} (hb : Mem A b) (h1 : men b (cells o) ≤ c)
    (h2 : ∀ e, bis b e (cells o) ≤ m) {x y : Sq} (hx : x ∈ cells o) (hy : y ∈ cells o)
    (hx' : x ∈ W) (hy' : y ∈ W) (hs : swOK b x y) : Re P T A W b (sw b x y) := by
  refine ⟨win_sw E.hP E.hT E.hA E.hc ho (fun i hi => hW _ (mem_cells.mpr ⟨i, hi, rfl⟩)) hb h1 h2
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

def sd (o o' : Nat) : List Sq := (cells o).filter fun s => !(cells o').contains s
def ov (o o' : Nat) : List Sq := (cells o).filter fun s => (cells o').contains s

def adjOK (o o' : Nat) : Bool :=
  (sd o o').countP (fun s => dk s == true) == 2 && (sd o o').countP (fun s => dk s == false) == 2 &&
  (sd o' o).length == 4 && (sd o o').length == 4 && (ov o o').any (fun s => dk s == true) &&
  (ov o o').any fun s => dk s == false

theorem mem_sd {o o' : Nat} {s : Sq} : s ∈ sd o o' ↔ s ∈ cells o ∧ s ∉ cells o' := by
  simp [sd]
theorem mem_ov {o o' : Nat} {s : Sq} : s ∈ ov o o' ↔ s ∈ cells o ∧ s ∈ cells o' := by
  simp [ov]

theorem cg_split (b : Board) (g : Nat → Bool) (l : List Sq) (p : Sq → Bool) :
    cg b g l = cg b g (l.filter p) + cg b g (l.filter fun s => !p s) := by
  simp only [cg]
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.countP_cons, List.filter_cons, ih]
    cases p a <;> simp [List.countP_cons] <;> omega

theorem countP_sub {α : Type} [DecidableEq α] (p : α → Bool) : ∀ {l l' : List α}, l.Nodup →
    (∀ x, x ∈ l → x ∈ l') → l.countP p ≤ l'.countP p
  | [], _, _, _ => by simp
  | a :: l, l', h, hs => by
    rw [List.nodup_cons] at h
    have h1 := (List.perm_cons_erase (hs a (by simp))).countP_eq p
    have h2 := countP_sub p (l := l) (l' := l'.erase a) h.2 fun x hx =>
      (List.mem_erase_of_ne fun e => h.1 (by rw [← e]; exact hx)).mpr (hs x (by simp [hx]))
    rw [h1, List.countP_cons, List.countP_cons]
    omega

theorem cg_sd (b : Board) (g : Nat → Bool) (o o' : Nat) :
    cg b g (cells o) = cg b g (ov o o') + cg b g (sd o o') := cg_split b g _ _

theorem ov_perm {o o' : Nat} (ho : org o) (ho' : org o') : (ov o' o).Perm (ov o o') := by
  have h1 : (ov o' o).Nodup := List.Pairwise.filter _ (nodup_cells ho')
  have h2 : (ov o o').Nodup := List.Pairwise.filter _ (nodup_cells ho)
  rw [List.perm_ext_iff_of_nodup h1 h2]
  intro s; rw [mem_ov, mem_ov]; exact And.comm

/-- The new window has at most four men more than the common part. -/
theorem men_next {o o' : Nat} (ho : org o) (ho' : org o') (ha : adjOK o o' = true) (b : Board) :
    men b (cells o') ≤ men b (ov o o') + 4 := by
  simp only [adjOK, Bool.and_eq_true, beq_iff_eq] at ha
  rw [men_cg, men_cg, cg_sd b _ o' o]
  have h1 : cg b gMan (ov o' o) = cg b gMan (ov o o') := (ov_perm ho ho').countP_eq _
  have h2 : cg b gMan (sd o' o) ≤ (sd o' o).length := List.countP_le_length
  omega

theorem countP_but_one {α : Type} [DecidableEq α] {p r : α → Bool} {q : α} : ∀ {l : List α},
    l.Nodup → (∀ y, y ∈ l → y ≠ q → p y = true → r y = true) → l.countP p ≤ l.countP r + 1
  | [], _, _ => by simp
  | a :: l, hl, h => by
    rw [List.nodup_cons] at hl
    rw [List.countP_cons, List.countP_cons]
    by_cases ha : a = q
    · have : l.countP p ≤ l.countP r := List.countP_mono_left fun x hx hp =>
        h x (by simp [hx]) (fun e => hl.1 (by rw [ha, ← e]; exact hx)) hp
      split <;> split <;> omega
    · have ih := countP_but_one hl.2 fun y hy => h y (by simp [hy])
      have := h a (by simp) ha
      cases hp : p a <;> cases hr : r a <;> simp_all <;> omega

theorem countP_new {α : Type} {p p' : α → Bool} {s : α} : ∀ {l : List α}, l.Nodup → s ∈ l →
    p s = false → p' s = true → (∀ t, t ∈ l → t ≠ s → p' t = p t) → l.countP p' = l.countP p + 1
  | [], _, h, _, _, _ => by cases h
  | a :: l, hl, h, h1, h2, h3 => by
    rw [List.nodup_cons] at hl
    rw [List.countP_cons, List.countP_cons]
    by_cases ha : a = s
    · subst ha
      have : l.countP p' = l.countP p := by
        apply List.countP_congr
        intro t ht
        rw [h3 t (by simp [ht]) fun e => hl.1 (e ▸ ht)]
      simp [h1, h2, this]
    · have hs : s ∈ l := by simpa [Ne.symm ha] using h
      rw [countP_new hl.2 hs h1 h2 fun t ht => h3 t (by simp [ht]), h3 a (by simp) ha]
      omega

/-- The squares of `l` that are not in `F`. -/
def rest (l F : List Sq) : List Sq := l.filter fun s => !F.contains s

theorem mem_rest {l F : List Sq} {s : Sq} : s ∈ rest l F ↔ s ∈ l ∧ s ∉ F := by simp [rest]

/-- A frozen square `f` holds a bishop, or no bishop of its colour is left outside the frozen
squares `F`; if it is empty, only bishops of the other colour are left. -/
def Fz (b : Board) (Rg F : List Sq) (f : Sq) : Prop :=
  (b f = none ∧ ∀ s, s ∈ rest Rg F → (b s).isSome = true → isB (b s) = true ∧ dk s = !dk f) ∨
  ((b f).isSome = true ∧ (isB (b f) = true ∨
    ∀ s, s ∈ rest Rg F → isB (b s) = true → dk s = !dk f))

theorem cg_zero {b : Board} {g : Nat → Bool} {l : List Sq} :
    cg b g l = 0 ↔ ∀ s, s ∈ l → g (ccod (b s) s) = false := by
  simp [cg, List.countP_eq_zero]

theorem Fz.iff {b : Board} {Rg F : List Sq} {f : Sq} : Fz b Rg F f ↔
    (b f = none ∧ cg b (fun j => gMan j && !gBis (!dk f) j) (rest Rg F) = 0) ∨
    ((b f).isSome = true ∧ (isB (b f) = true ∨ cg b (gBis (dk f)) (rest Rg F) = 0)) := by
  simp only [Fz, cg_zero, gMan_ccod, gBis_ccod]
  have h1 : ∀ s, ((b s).isSome = true → isB (b s) = true ∧ dk s = !dk f) ↔
      ((b s).isSome && !(isB (b s) && dk s == !dk f)) = false := by
    intro s; cases (b s).isSome <;> cases isB (b s) <;> cases dk s <;> cases dk f <;> simp
  have h2 : ∀ s, (isB (b s) = true → dk s = !dk f) ↔ (isB (b s) && dk s == dk f) = false := by
    intro s; cases isB (b s) <;> cases dk s <;> cases dk f <;> simp
  simp only [h1, h2]

theorem nodup_rest {l F : List Sq} (h : l.Nodup) : (rest l F).Nodup := List.Pairwise.filter _ h

/-- Moves outside the frozen squares keep the property. -/
theorem Fz.re {b b1 : Board} {Rg F W : List Sq} {f : Sq} (hf : f ∈ F) (hR : Rg.Nodup)
    (hW : ∀ s, s ∈ W → s ∈ rest Rg F) (h : Re P T A W b b1) (hz : Fz b Rg F f) :
    Fz b1 Rg F f := by
  have e : b1 f = b f := h.off f fun h => (mem_rest.mp (hW f h)).2 hf
  rw [Fz.iff] at hz ⊢
  rw [e, h.cg _ _ (nodup_rest hR) hW, h.cg _ _ (nodup_rest hR) hW]
  exact hz

/-- Few men in the next window, with the man on `q` left in its place. -/
theorem push (E : Env P T A c m) {o o' : Nat} (ho : org o) (ho' : org o')
    (ha : adjOK o o' = true) {Rg F : List Sq} (hR : Rg.Nodup) (hc : ∀ s, s ∈ cells o → s ∈ Rg)
    (hc' : ∀ s, s ∈ cells o' → s ∈ Rg) (hW : ∀ s, s ∈ Rg → A s = FULL)
    (hF : (∀ f, f ∈ F → f ∉ cells o) ∨ (∀ f, f ∈ F → f ∉ cells o')) {q : Sq} (hq : q ∈ ov o o') :
    ∀ (k : Nat) (b : Board), Mem A b → men b (cells o) ≤ c → (∀ e, bis b e Rg ≤ m) →
      (∀ f, f ∈ F → f ∈ cells o → Fz b Rg F f) → 4 ≤ men b (sd o o') + k →
      ∃ b1, Re P T A (rest (cells o) F) b b1 ∧ men b1 (cells o') ≤ c ∧ b1 q = b q := by
  intro k
  induction k with
  | zero =>
    intro b hb h1 _ _ h4
    have h5 := men_next ho ho' ha b
    have h6 := cg_sd b gMan o o'
    rw [← men_cg, ← men_cg, ← men_cg] at h6
    exact ⟨b, Re.refl hb, by omega, rfl⟩
  | succ k ih =>
    intro b hb h1 h2 h3 h4
    by_cases hdone : men b (cells o') ≤ c
    · exact ⟨b, Re.refl hb, hdone, rfl⟩
    have h2' : ∀ e, bis b e (cells o) ≤ m := by
      intro e
      refine Nat.le_trans ?_ (h2 e)
      exact countP_sub _ (nodup_cells ho) hc
    have hsdn : (sd o o').Nodup := List.Pairwise.filter _ (nodup_cells ho)
    have hovn : (ov o o').Nodup := List.Pairwise.filter _ (nodup_cells ho)
    have hnext := men_next ho ho' ha b
    have hsum := cg_sd b gMan o o'
    rw [← men_cg, ← men_cg, ← men_cg] at hsum
    have hac := ha
    simp only [adjOK, Bool.and_eq_true, beq_iff_eq] at hac
    obtain ⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, -⟩, -⟩ := hac
    have hovF : ∀ y, y ∈ ov o o' → y ∉ F := by
      intro y hy hyF
      rw [mem_ov] at hy
      rcases hF with h | h
      · exact h y hyF hy.1
      · exact h y hyF hy.2
    have hWc : ∀ s, s ∈ cells o → A s = FULL := fun s hs => hW s (hc s hs)
    -- one exchange that brings a man to an empty square of the strip
    have use : ∀ b', Re P T A (rest (cells o) F) b b' → b' q = b q → men b' (sd o o') = men b (sd o o') →
        ∀ s y, s ∈ sd o o' → s ∉ F → b' s = none → y ∈ ov o o' → y ≠ q → (b' y).isSome = true →
        swOK b' s y → ∃ b1, Re P T A (rest (cells o) F) b b1 ∧ men b1 (cells o') ≤ c ∧ b1 q = b q := by
      intro b' r hq' hm s y hs hsF hbs hy hyq hby hsw
      have hs' := mem_sd.mp hs
      have hy' := mem_ov.mp hy
      have hWl : ∀ s, s ∈ rest (cells o) F → s ∈ cells o := fun s h => (mem_rest.mp h).1
      have hWR : ∀ s, s ∈ rest (cells o) F → s ∈ Rg := fun s h => hc s (hWl s h)
      have r2 := Re.swap E ho hWc r.mem
        (by rw [men_cg, r.cg _ _ (nodup_cells ho) hWl, ← men_cg]; exact h1)
        (fun e => by rw [bis_cg, r.cg _ _ (nodup_cells ho) hWl, ← bis_cg]; exact h2' e)
        hs'.1 hy'.1 (mem_rest.mpr ⟨hs'.1, hsF⟩) (mem_rest.mpr ⟨hy'.1, hovF y hy⟩) hsw
      have r3 := r.trans r2
      have hsq : s ≠ q := by rintro rfl; exact hs'.2 (mem_ov.mp hq).2
      have hsy : s ≠ y := by rintro rfl; exact hs'.2 hy'.2
      have hnew : men (sw b' s y) (sd o o') = men b' (sd o o') + 1 := by
        refine countP_new hsdn hs ?_ ?_ ?_
        · simp [hbs]
        · rw [sw_left]; exact hby
        · intro t ht hts
          rw [sw_off hts]
          rintro rfl; exact (mem_sd.mp ht).2 hy'.2
      obtain ⟨b1, r4, h5, h6⟩ := ih (sw b' s y) r2.mem
        (by rw [men_cg, r3.cg _ _ (nodup_cells ho) hWl, ← men_cg]; exact h1)
        (fun e => by rw [bis_cg, r3.cg _ _ hR hWR, ← bis_cg]; exact h2 e)
        (fun f hf hfo => Fz.re hf hR
          (fun s h => mem_rest.mpr ⟨hWR s h, (mem_rest.mp h).2⟩) r3 (h3 f hf hfo))
        (by rw [hnew, hm]; omega)
      refine ⟨b1, r3.trans r4, h5, ?_⟩
      rw [h6, sw_off (Ne.symm hsq) (Ne.symm hyq), hq']
    -- there is an empty square in the strip
    have hemp : ∃ s, s ∈ sd o o' ∧ b s = none := by
      apply Classical.byContradiction
      intro h
      have : men b (sd o o') = (sd o o').length := by
        rw [men, List.countP_eq_length]
        intro s hs
        cases hbs : b s with
        | none => exact absurd ⟨s, hs, hbs⟩ h
        | some _ => rfl
      omega
    obtain ⟨s, hs, hbs⟩ := hemp
    have hs' := mem_sd.mp hs
    by_cases hsF : s ∈ F
    · -- only bishops of one colour are left
      exfalso
      rcases h3 s hsF hs'.1 with ⟨-, h5⟩ | ⟨h5, -⟩
      · have hF' : ∀ f, f ∈ F → f ∉ cells o' := by
          rcases hF with h | h
          · exact absurd hs'.1 (h s hsF)
          · exact h
        have : men b (cells o') ≤ bis b (!dk s) Rg := by
          have h6 : men b (cells o') ≤ bis b (!dk s) (cells o') := by
            refine List.countP_mono_left fun t ht hbt => ?_
            have := h5 t (mem_rest.mpr ⟨hc' t ht, fun h => hF' t h ht⟩) hbt
            simp [this.1, this.2]
          refine Nat.le_trans h6 ?_
          exact countP_sub _ (nodup_cells ho') hc'
        have := h2 (!dk s)
        have := E.hm
        omega
      · rw [hbs] at h5; cases h5
    by_cases hA1 : ∃ y, y ∈ ov o o' ∧ y ≠ q ∧ (b y).isSome = true ∧ (isB (b y) = false ∨ dk y = dk s)
    · obtain ⟨y, hy, hyq, hby, h5⟩ := hA1
      refine use b (Re.refl hb) rfl rfl s y hs hsF hbs hy hyq hby ?_
      rcases h5 with h5 | h5
      · exact .inr ⟨by rw [hbs]; rfl, h5⟩
      · exact .inl h5.symm
    have hB : ∀ y, y ∈ ov o o' → y ≠ q → (b y).isSome = true → isB (b y) = true ∧ dk y = !dk s := by
      intro y hy hyq hby
      constructor
      · cases h : isB (b y) with
        | true => rfl
        | false => exact absurd ⟨y, hy, hyq, hby, .inl h⟩ hA1
      · have : dk y ≠ dk s := fun h => hA1 ⟨y, hy, hyq, hby, .inr h⟩
        revert this; cases dk y <;> cases dk s <;> simp
    by_cases hY : ∃ y, y ∈ ov o o' ∧ y ≠ q ∧ (b y).isSome = true
    · obtain ⟨y, hy, hyq, hby⟩ := hY
      obtain ⟨hyB, hyd⟩ := hB y hy hyq hby
      by_cases hC : ∃ t, t ∈ sd o o' ∧ t ∉ F ∧ dk t = !dk s ∧ isB (b t) = false
      · obtain ⟨t, ht, htF, htd, htB⟩ := hC
        have ht' := mem_sd.mp ht
        cases hbt : b t with
        | none =>
          exact use b (Re.refl hb) rfl rfl t y ht htF hbt hy hyq hby (.inl (by rw [htd, hyd]))
        | some r =>
          -- the man on `t` goes to `s`, the bishop on `y` goes to `t`
          have hsw : swOK b s t := .inr ⟨by rw [hbs]; rfl, htB⟩
          have hWl : ∀ s, s ∈ rest (cells o) F → s ∈ cells o := fun s h => (mem_rest.mp h).1
          have r1 : Re P T A (rest (cells o) F) b (sw b s t) := Re.swap E ho hWc hb h1 h2' hs'.1 ht'.1
            (mem_rest.mpr ⟨hs'.1, hsF⟩) (mem_rest.mpr ⟨ht'.1, htF⟩) hsw
          have hne : ∀ x, x ∈ ov o o' → x ≠ s ∧ x ≠ t := fun x hx =>
            ⟨fun e => hs'.2 (e ▸ (mem_ov.mp hx).2), fun e => ht'.2 (e ▸ (mem_ov.mp hx).2)⟩
          have ey : sw b s t y = b y := sw_off (hne y hy).1 (hne y hy).2
          refine use (sw b s t) r1 (sw_off (hne q hq).1 (hne q hq).2) ?_ t y ht htF ?_ hy hyq ?_
            (.inl (by rw [htd, hyd]))
          · rw [men_cg, men_cg]; exact cg_sw hsw _ hsdn hs ht
          · rw [sw_right, hbs]
          · rw [ey]; exact hby
      · exfalso
        have hD : ∀ t, t ∈ sd o o' → dk t = !dk s → isB (b t) = true := by
          intro t ht htd
          by_cases htF : t ∈ F
          · have hyr : y ∈ rest Rg F := mem_rest.mpr ⟨hc y (mem_ov.mp hy).1, hovF y hy⟩
            rcases h3 t htF (mem_sd.mp ht).1 with ⟨-, h5⟩ | ⟨-, h5 | h5⟩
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
        have e1 : 2 ≤ bis b (!dk s) (sd o o') := by
          have : (sd o o').countP (fun t => dk t == !dk s) = 2 := by
            cases dk s
            · exact a1
            · exact a2
          rw [← this]
          refine List.countP_mono_left fun t ht h => ?_
          have h := beq_iff_eq.mp h
          simp [hD t ht h, h]
        have e2 : men b (ov o o') ≤ bis b (!dk s) (ov o o') + 1 := by
          refine countP_but_one (q := q) hovn fun t ht htq hbt => ?_
          have := hB t ht htq hbt
          simp [this.1, this.2]
        have e3 := cg_sd b (gBis (!dk s)) o o'
        rw [← bis_cg, ← bis_cg, ← bis_cg] at e3
        have e4 := h2' (!dk s)
        have e5 := E.hm
        omega
    · exfalso
      have e2 : men b (ov o o') ≤ (ov o o').countP (fun _ => false) + 1 := by
        refine countP_but_one (q := q) hovn fun t ht htq hbt => ?_
        exact absurd ⟨t, ht, htq, hbt⟩ hY
      have e5 := E.hm
      have e6 := E.h2
      simp at e2
      omega

end Chess.WonRegion
