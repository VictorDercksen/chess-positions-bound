import ChessBound.R6TabSide
/-!
# Table for typed squares, part 5: from the statements to the letters of one side

* `wm1_ok`, `wm2_ok`: letters of `M` against a table, for the colors that the geometry gives;
* `NN2_le`: `NN2` as a sum over the splits;
* `drp`: bad shapes. `e` doubly classified officers lose their class at `D`'s king; the number of letterings does not get smaller, and the
  weight grows by at most the `e`-th power of a fixed factor.
-/

namespace Chess.R5.T.Typ
open Count
set_option linter.constructorNameAsVariable false
set_option exponentiation.threshold 1000000

/-! ## Colors -/

/-- Colors at `D`'s king as in `R6.Col6`. -/
def Cd (c : Bool) (X : List Of) : Prop := ∀ x ∈ X, (x.d = .g → x.dark = c) ∧ (x.d = .h → x.dark = !c)

/-- Classes at `D`'s king with colors, exchanged if `c = false`. -/
def cl (c : Bool) (X : List Of) : List (Fl × Bool) := X.map fun x => (x.d, if c then x.dark else !x.dark)

theorem cl_countP (c : Bool) (X : List Of) (f : Fl) : (cl c X).countP (fun x => decide (x.1 = f)) = kd (X.map fl2) f := by
  unfold cl kd; rw [List.countP_map, List.countP_map]; rfl

theorem cl_g {c : Bool} {X : List Of} (h : Cd c X) : (cl c X).count (.g, false) = 0 := by
  rw [List.count_eq_zero]; intro hm
  obtain ⟨x, hx, hx2⟩ := List.mem_map.1 hm
  have h1 := (h x hx).1 (congrArg Prod.fst hx2)
  have h2 := congrArg Prod.snd hx2
  simp only [h1] at h2; cases c <;> simp at h2

theorem cl_h {c : Bool} {X : List Of} (h : Cd c X) : (cl c X).count (.h, true) = 0 := by
  rw [List.count_eq_zero]; intro hm
  obtain ⟨x, hx, hx2⟩ := List.mem_map.1 hm
  have h1 := (h x hx).2 (congrArg Prod.fst hx2)
  have h2 := congrArg Prod.snd hx2
  simp only [h1] at h2; cases c <;> simp at h2

theorem wm_cl (E : Nat) (c : Bool) (X : List Of) : wm E X = WW 1 E (cl c X) := by
  rw [wm_WW]
  cases c with
  | true => rfl
  | false => rw [WW_flip, List.map_map]; rfl

noncomputable def limS (P : List Nat) (F : Nat) (p : Nat × Nat × Nat × Nat) (E : Nat) : Nat :=
  cfP P F (45 * (p.1 + p.2.1) + 9 * p.2.2.1 + p.2.2.2) E

theorem wm1_ok {P : List Nat} (hM : ∀ u < 17, chkU true 1 5 (limS P) u = true) (X : List Of) (E : Nat) (c : Bool) (hc : Cd c X)
    (hE : E ≤ 8) (hL : Lim (kd (X.map fl2))) : wm E X ≤ liftK (cfP P) (kd (X.map fl2)) E := by
  rw [wm_cl E c]
  obtain ⟨l1, l2, l3⟩ := hL
  have h2 := count_two (cl c X) .o
  rw [cl_countP] at h2
  have := side_ok (γ := true) (c := 1) (a5 := 5) (lim := limS P) (G := cfP P) (by omega) (fun _ _ _ => rfl) hM (cl c X) (cl_g hc) (cl_h hc)
    (by omega) (by rw [cl_countP]; exact l1) (by rw [cl_countP]; exact l2) (by rw [cl_countP]; exact l3) hE
  simp only [cl_countP] at this
  exact this

/-! ## Marked men -/

/-- Marked men with their kinds, without a class. -/
def mz (mk : List R6.Mark) (κ : List Kind) : List (Of × Kind) := (mk.zip κ).map fun y => (⟨.n, .n, y.1.2⟩, y.2)

/-- Letters for men of `M` and kinds of the marked men: no attacker among `X`, at most `E` promoted. -/
def wm2 (mk : List R6.Mark) (E : Nat) (X : List Of) : Nat :=
  S (pi (X.map fun _ => K4)) fun u => S (pi (mk.map (·.1))) fun κ =>
    if (X.zip u).countP (fun y => hits y.1.d y.2) ≤ 0 ∧ ex1 (X.zip u ++ mz mk κ) ≤ E then 1 else 0

theorem mz_count (mk : List R6.Mark) (c : Bool) (hc : ∀ m ∈ mk, R6.mkCol c m) : ∀ κ ∈ pi (mk.map (·.1)),
    (∀ k, (mz mk κ).countP (fun y => decide (y.2 = k)) = κ.countP fun k' => decide (k' = k)) ∧
    (mz mk κ).countP (fun y => decide (y.2 = .bishop) && y.1.dark) = (if c then κ.countP fun k => decide (k = .bishop) else 0) ∧
    (mz mk κ).countP (fun y => decide (y.2 = .bishop) && !y.1.dark) = (if c then 0 else κ.countP fun k => decide (k = .bishop)) := by
  induction mk with
  | nil => intro κ hκ; simp [pi] at hκ; subst hκ; cases c <;> simp [mz]
  | cons m mk ih =>
    intro κ hκ
    simp only [List.map_cons, pi, List.mem_flatMap, List.mem_map] at hκ
    obtain ⟨k, hk, w, hw, rfl⟩ := hκ
    obtain ⟨i1, i2, i3⟩ := ih (fun x hx => hc x (List.mem_cons_of_mem _ hx)) w (by simpa using hw)
    have e : mz (m :: mk) (k :: w) = (⟨.n, .n, m.2⟩, k) :: mz mk w := rfl
    have hb : k = .bishop → m.2 = c := by
      intro h; subst h
      rcases hc m List.mem_cons_self with h | h | h | h
      · rw [h] at hk; simp at hk
      · rw [h] at hk; simp at hk
      · exact h.2
      · rw [h.1] at hk; simp at hk
    refine ⟨fun k' => ?_, ?_, ?_⟩
    · rw [e, List.countP_cons, List.countP_cons, i1]
    · rw [e, List.countP_cons, i2]
      by_cases h : k = .bishop
      · subst h; simp only [hb rfl]; cases c <;> simp
      · cases c <;> simp [h]
    · rw [e, List.countP_cons, i3]
      by_cases h : k = .bishop
      · subst h; simp only [hb rfl]; cases c <;> simp
      · cases c <;> simp [h]

theorem mm_count (κ : List Kind) : (∀ k, (mm κ).countP (fun y => decide (y.2 = k)) = κ.countP fun k' => decide (k' = k)) ∧
    (mm κ).countP (fun y => decide (y.2 = .bishop) && y.1.2) = κ.countP (fun k => decide (k = .bishop)) ∧
    (mm κ).countP (fun y => decide (y.2 = .bishop) && !y.1.2) = 0 := by
  unfold mm
  refine ⟨fun k => by rw [List.countP_map]; rfl, by rw [List.countP_map]; congr 1; funext k; simp, ?_⟩
  rw [List.countP_map, List.countP_eq_zero]; intro k _; simp

theorem wm2_cl (mk : List R6.Mark) (c : Bool) (hcol : ∀ m ∈ mk, R6.mkCol c m) (E : Nat) (X : List Of) :
    wm2 mk E X = WWm (mk.map (·.1)) E (cl c X) := by
  unfold wm2 WWm cl
  rw [List.map_map]
  apply S_congr; intro u _
  apply S_congr; intro κ hκ
  obtain ⟨m1, m2, m3⟩ := mz_count mk c hcol κ hκ
  obtain ⟨n1, n2, n3⟩ := mm_count κ
  apply ite_iff
  have e1 : hc ((X.map fun x => (x.d, if c then x.dark else !x.dark)).zip u) = (X.zip u).countP fun y => hits y.1.d y.2 := by
    unfold T.hc; rw [List.zip_map_left, List.countP_map]; rfl
  have e2 : ex1 (X.zip u ++ mz mk κ) = exS 0 0 0 0 0 (mm κ ++ (X.map fun x => (x.d, if c then x.dark else !x.dark)).zip u) := by
    unfold ex1 exS
    simp only [List.countP_append, m1, m2, m3, n1, n2, n3]
    rw [List.zip_map_left]
    simp only [List.countP_map]
    cases c <;> simp [Function.comp_def] <;> omega
  rw [e1, e2]

theorem wm2_ok {P : List Nat} {sc N r : Nat} {tys : List (List (List Kind) × Nat)} {mk : List R6.Mark} (ht : (mk.map (·.1), r) ∈ tys)
    (hK : okT N (mk.map (·.1)) = true) (h : ∀ u < 17, chkU2 P sc N tys u = true) (X : List Of) (E : Nat) (c : Bool)
    (hm : ∀ m ∈ mk, R6.mkCol c m) (hc : Cd c X) (hE : E ≤ 8) (hL : Lim (kd (X.map fl2))) :
    sc * wm2 mk E X ≤ r * liftK (cfP P) (kd (X.map fl2)) E := by
  rw [wm2_cl mk c hm]
  obtain ⟨l1, l2, l3⟩ := hL
  have := side2_ok ht hK h (cl c X) (cl_g hc) (cl_h hc) (by rw [cl_countP]; exact l1) (by rw [cl_countP]; exact l2)
    (by rw [cl_countP]; exact l3) hE
  simp only [cl_countP] at this
  exact this

/-! ## `NN2` as a sum over the splits -/

theorem sd_append (c : Color) (x y : List (Of × Piece)) : sd c (x ++ y) = sd c x ++ sd c y := List.filterMap_append

theorem sd_mz (mk : List R6.Mark) (κ : List Kind) :
    sd .white ((mk.zip κ).map fun y => ((⟨.n, .n, y.1.2⟩ : Of), (⟨.white, y.2⟩ : Piece))) = mz mk κ ∧
    sd .black ((mk.zip κ).map fun y => ((⟨.n, .n, y.1.2⟩ : Of), (⟨.white, y.2⟩ : Piece))) = [] := by
  unfold mz
  generalize mk.zip κ = z
  induction z with
  | nil => exact ⟨rfl, rfl⟩
  | cons y z ih =>
    unfold sd at ih ⊢
    simp only [List.map_cons, List.filterMap_cons]
    exact ⟨by simp only [ite_true]; rw [ih.1], by simp [ih.2]⟩

theorem NN2_le (a b f : Nat) (l : List Of) (mk : List R6.Mark) (ha : a ≤ 8) (hb : b ≤ 8) :
    R6.NN2 a b f l mk ≤ if 2 * a + 2 * b + (l.length + mk.length) ≤ 38 + f then
      S (spl l) (fun p => S (pi (p.2.map fun _ => K4)) fun v =>
        if noh (p.2.zip v) = true ∧ ex1 (p.2.zip v) ≤ min (8 - b) (38 + f - (2 * a + 2 * b + (l.length + mk.length))) then
          wm2 mk (min (8 - a) (38 + f - (2 * a + 2 * b + (l.length + mk.length)) - ex1 (p.2.zip v))) p.1 else 0) else 0 := by
  have key : ∀ τ ∈ pi (l.map fun _ => Lt), ∀ κ ∈ pi (mk.map (·.1)),
      R6.okZ a b f (l.zip τ ++ (mk.zip κ).map fun y => (⟨.n, .n, y.1.2⟩, ⟨.white, y.2⟩)) = true →
      2 * a + 2 * b + (l.length + mk.length) ≤ 38 + f ∧
      (sd .white (l.zip τ)).countP (fun y => hits y.1.d y.2) ≤ 0 ∧ noh (sd .black (l.zip τ)) = true ∧
      a + ex1 (sd .white (l.zip τ) ++ mz mk κ) ≤ 8 ∧ b + ex1 (sd .black (l.zip τ)) ≤ 8 ∧
      2 * a + 2 * b + (l.length + mk.length) + (ex1 (sd .white (l.zip τ) ++ mz mk κ) + ex1 (sd .black (l.zip τ))) ≤ 38 + f := by
    intro τ hτ κ hκ h
    have l1 : τ.length = l.length := by simpa using length_of_mem_pi hτ
    have l2 : κ.length = mk.length := by simpa using length_of_mem_pi hκ
    unfold R6.okZ at h
    simp only [Bool.and_eq_true, exL_sd, sd_append, (sd_mz mk κ).1, (sd_mz mk κ).2, List.append_nil, List.length_append, List.length_map,
      List.length_zip, l1, l2, Nat.min_self, List.all_append] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    have h3 := Nat.le_of_ble_eq_true h3
    have h4 := Nat.le_of_ble_eq_true h4
    have h5 := Nat.le_of_ble_eq_true h5
    refine ⟨by omega, ?_, ?_, h3, h4, by omega⟩
    · rw [sd_countP .white fun o k => hits o.d k, Nat.le_zero, List.countP_eq_zero]
      intro y hy
      have := List.all_eq_true.1 h2.1 y hy
      intro hh
      rw [hh] at this; cases this
    · unfold noh
      have h1 := h1.1
      rw [List.all_eq_true] at h1 ⊢
      intro y hy
      unfold sd at hy
      obtain ⟨w, hw, hw2⟩ := List.mem_filterMap.1 hy
      have := h1 w hw
      split at hw2
      · rename_i hc; cases hw2; simpa [hc] using this
      · cases hw2
  by_cases hn : 2 * a + 2 * b + (l.length + mk.length) ≤ 38 + f
  · rw [ite_eq_left hn]
    generalize hC : 38 + f - (2 * a + 2 * b + (l.length + mk.length)) = C at *
    let G : List (Of × Kind) → List (Of × Kind) → Nat := fun x y => S (pi (mk.map (·.1))) fun κ =>
      if x.countP (fun y => hits y.1.d y.2) ≤ 0 ∧ noh y = true ∧ ex1 (x ++ mz mk κ) ≤ 8 - a ∧ ex1 y ≤ 8 - b ∧
        ex1 (x ++ mz mk κ) + ex1 y ≤ C then 1 else 0
    have h1 : R6.NN2 a b f l mk ≤ S (pi (l.map fun _ => Lt)) fun τ => G (sd .white (l.zip τ)) (sd .black (l.zip τ)) := by
      unfold R6.NN2; apply S_mono; intro τ hτ
      apply S_mono; intro κ hκ
      apply ite_le_ite
      intro h
      obtain ⟨_, h2, h3, h4, h5, h6⟩ := key τ hτ κ hκ h
      exact ⟨h2, h3, by omega, by omega, by omega⟩
    refine Nat.le_trans h1 ?_
    rw [S_split]
    apply S_mono; intro p _
    rw [S_comm]
    apply S_mono; intro v _
    by_cases h : noh (p.2.zip v) = true ∧ ex1 (p.2.zip v) ≤ min (8 - b) C
    · rw [ite_eq_left h]
      unfold wm2
      apply S_mono; intro u _
      apply S_mono; intro κ _
      apply ite_le_ite
      rintro ⟨h2, _, h4, h5, h6⟩
      exact ⟨h2, by omega⟩
    · rw [ite_eq_right h, S_eq_zero]; · exact Nat.le_refl _
      intro u _
      apply S_eq_zero; intro κ _
      apply ite_eq_right
      rintro ⟨_, h3, h4, h5, h6⟩
      exact h ⟨h3, by omega⟩
  · rw [ite_eq_right hn]
    unfold R6.NN2
    rw [S_eq_zero]; · exact Nat.le_refl _
    intro τ hτ
    apply S_eq_zero; intro κ hκ
    apply ite_eq_right
    intro h; exact hn (key τ hτ κ hκ h).1

/-! ## Bad shapes -/

/-- `l'` is `l` with some classes at `D`'s king dropped. -/
inductive Dr : List Of → List Of → Prop
  | nil : Dr [] []
  | same (x : Of) {l l' : List Of} : Dr l l' → Dr (x :: l) (x :: l')
  | drop (x : Of) {l l' : List Of} : Dr l l' → Dr (x :: l) (⟨x.m, .n, x.dark⟩ :: l')

theorem Dr.refl (l : List Of) : Dr l l := by
  induction l with
  | nil => exact .nil
  | cons x l ih => exact .same x ih

theorem Dr.len {l l' : List Of} (h : Dr l l') : l'.length = l.length := by
  induction h with
  | nil => rfl
  | same _ _ ih => simp [ih]
  | drop _ _ ih => simp [ih]

theorem Dr.maps {l l' : List Of} (h : Dr l l') {α : Type} (a : α) : (l'.map fun _ => a) = l.map fun _ => a := by
  rw [List.map_const', List.map_const', h.len]

theorem Dr.cm {l l' : List Of} (h : Dr l l') (q : Fl → Bool) : l'.countP (fun x => q x.m) = l.countP fun x => q x.m := by
  induction h with
  | nil => rfl
  | same _ _ ih => rw [List.countP_cons, List.countP_cons, ih]
  | drop _ _ ih => rw [List.countP_cons, List.countP_cons, ih]

theorem Dr.cd {l l' : List Of} (h : Dr l l') {c : Fl} (hc : c ≠ .n) : l'.countP (fun x => x.d = c) ≤ l.countP fun x => x.d = c := by
  induction h with
  | nil => exact Nat.le_refl _
  | same _ _ ih => rw [List.countP_cons, List.countP_cons]; omega
  | drop x _ ih =>
    rw [List.countP_cons, List.countP_cons]
    have : decide ((⟨x.m, .n, x.dark⟩ : Of).d = c) = false := decide_eq_false fun h => hc h.symm
    simp only [this]; simp; omega

theorem Dr.mem {l l' : List Of} (h : Dr l l') : ∀ y ∈ l', ∃ x ∈ l, y.m = x.m ∧ y.dark = x.dark ∧ (y.d = x.d ∨ y.d = .n) := by
  induction h with
  | nil => intro y hy; cases hy
  | same x _ ih =>
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨y, List.mem_cons_self, rfl, rfl, .inl rfl⟩
    · obtain ⟨x, hx, h⟩ := ih y hy; exact ⟨x, List.mem_cons_of_mem _ hx, h⟩
  | drop x _ ih =>
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨x, List.mem_cons_self, rfl, rfl, .inr rfl⟩
    · obtain ⟨x, hx, h⟩ := ih y hy; exact ⟨x, List.mem_cons_of_mem _ hx, h⟩

theorem Dr.few {l l' : List Of} (h : Dr l l') {tm td : Nat} (hF : R6.Few6 tm td l) : R6.Few6 tm td l' where
  m := fun c hc => by rw [h.cm fun x => decide (x = c)]; exact hF.m c hc
  d := fun c hc => Nat.le_trans (h.cd hc) (hF.d c hc)

theorem Dr.col {l l' : List Of} (h : Dr l l') {c : Bool} (hF : R6.Col6 c l) : R6.Col6 c l' where
  m := by
    obtain ⟨c', hc⟩ := hF.m
    refine ⟨c', fun y hy hm => ?_⟩
    obtain ⟨x, hx, h1, h2, _⟩ := h.mem y hy
    rw [h2]; exact hc x hx (h1 ▸ hm)
  d := by
    intro y hy
    obtain ⟨x, hx, _, h2, h3⟩ := h.mem y hy
    have := hF.d x hx
    rw [h2]
    rcases h3 with h3 | h3
    · rw [h3]; exact this
    · rw [h3]; exact ⟨fun h => (by cases h), fun h => (by cases h)⟩

/-- Conditions that do not use the class at `D`'s king do not change, and there are not more attackers. -/
theorem Dr.zip {l l' : List Of} (h : Dr l l') (τ : List Piece) :
    (∀ q : Fl → Bool → Piece → Bool, (l'.zip τ).countP (fun y => q y.1.m y.1.dark y.2) = (l.zip τ).countP fun y => q y.1.m y.1.dark y.2) ∧
    (l'.zip τ).countP (fun y => decide (y.2.color = .white) && hits y.1.d y.2.kind) ≤
      (l.zip τ).countP fun y => decide (y.2.color = .white) && hits y.1.d y.2.kind := by
  induction h generalizing τ with
  | nil => exact ⟨fun _ => rfl, Nat.le_refl _⟩
  | same x _ ih =>
    cases τ with
    | nil => simp
    | cons t τ =>
      obtain ⟨h1, h2⟩ := ih τ
      simp only [List.zip_cons_cons, List.countP_cons]
      exact ⟨fun q => by rw [h1 q], by omega⟩
  | drop x _ ih =>
    cases τ with
    | nil => simp
    | cons t τ =>
      obtain ⟨h1, h2⟩ := ih τ
      simp only [List.zip_cons_cons, List.countP_cons]
      refine ⟨fun q => by rw [h1 q], ?_⟩
      have : hits .n t.kind = false := by cases t.kind <;> rfl
      simp only [this, Bool.and_false]; simp; omega

theorem Dr.exL {l l' : List Of} (h : Dr l l') (τ : List Piece) (c : Color) (r : List (Of × Piece)) :
    exL c (l'.zip τ ++ r) = exL c (l.zip τ ++ r) := by
  have h1 := (h.zip τ).1
  unfold R5.exL
  simp only [List.countP_append]
  rw [h1 fun _ _ p => decide (p = ⟨c, .queen⟩), h1 fun _ _ p => decide (p = ⟨c, .rook⟩), h1 fun _ _ p => decide (p = ⟨c, .knight⟩),
    h1 fun _ d p => decide (p = ⟨c, .bishop⟩ ∧ d = true), h1 fun _ d p => decide (p = ⟨c, .bishop⟩ ∧ d = false)]

theorem all_countP {α : Type} (q : α → Bool) (l : List α) : l.all (fun x => !q x) = true ↔ l.countP q = 0 := by
  rw [List.all_eq_true, List.countP_eq_zero]
  exact forall_congr' fun x => forall_congr' fun _ => by simp

theorem Dr.NN {l l' : List Of} (h : Dr l l') (a b f : Nat) : NN a b f l ≤ NN a b f l' := by
  unfold R5.NN
  rw [h.maps]
  apply S_mono; intro τ _
  apply ite_le_ite
  unfold okL
  have e := fun c => h.exL τ c []
  simp only [List.append_nil] at e
  simp only [e, h.len, Bool.and_eq_true]
  rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
  refine ⟨⟨⟨⟨?_, ?_⟩, h3⟩, h4⟩, h5⟩
  · rw [all_countP (fun y : Of × Piece => decide (y.2.color = .black) && hits y.1.m y.2.kind)] at h1 ⊢
    rw [(h.zip τ).1 fun m _ p => decide (p.color = .black) && hits m p.kind]; exact h1
  · exact Nat.ble_eq_true_of_le (Nat.le_trans (h.zip τ).2 (Nat.le_of_ble_eq_true h2))

theorem Dr.NN2 {l l' : List Of} (h : Dr l l') (a b f : Nat) (mk : List R6.Mark) : R6.NN2 a b f l mk ≤ R6.NN2 a b f l' mk := by
  unfold R6.NN2
  rw [h.maps]
  apply S_mono; intro τ _
  apply S_mono; intro κ _
  apply ite_le_ite
  unfold R6.okZ
  have hl : (l'.zip τ).length = (l.zip τ).length := by rw [List.length_zip, List.length_zip, h.len]
  simp only [h.exL τ, List.length_append, hl, List.all_append, Bool.and_eq_true]
  rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
  refine ⟨⟨⟨⟨⟨?_, h1.2⟩, ⟨?_, h2.2⟩⟩, h3⟩, h4⟩, h5⟩
  · have h1 := h1.1
    rw [all_countP (fun y : Of × Piece => decide (y.2.color = .black) && hits y.1.m y.2.kind)] at h1 ⊢
    rw [(h.zip τ).1 fun m _ p => decide (p.color = .black) && hits m p.kind]; exact h1
  · have h2 := h2.1
    rw [all_countP (fun y : Of × Piece => decide (y.2.color = .white) && hits y.1.d y.2.kind)] at h2 ⊢
    exact Nat.le_zero.1 (Nat.le_trans (h.zip τ).2 (Nat.le_of_eq h2))

/-- The first `e` doubly classified officers lose their class at `D`'s king. -/
def drp : Nat → List Of → List Of
  | 0, l => l
  | _ + 1, [] => []
  | e + 1, x :: l => if x.m ≠ .n ∧ x.d ≠ .n then ⟨x.m, .n, x.dark⟩ :: drp e l else x :: drp (e + 1) l

theorem drp_ok (e : Nat) (l : List Of) (he : e ≤ R6.dbl6 l) (p q : Fl → Nat) (lo : Nat) (hlo : ∀ c, lo ≤ q c) :
    Dr l (drp e l) ∧ R6.dbl6 (drp e l) + e = R6.dbl6 l ∧ R6.fre6 (drp e l) = R6.fre6 l ∧
      ((drp e l).map fun x => p x.m * q x.d).prod * lo ^ e ≤ (l.map fun x => p x.m * q x.d).prod * q .n ^ e := by
  induction l generalizing e with
  | nil =>
    cases e with
    | zero => exact ⟨.refl _, rfl, rfl, Nat.le_refl _⟩
    | succ e => simp [R6.dbl6] at he
  | cons x l ih =>
    cases e with
    | zero => exact ⟨.refl _, rfl, rfl, by simp [drp]⟩
    | succ e =>
      unfold R6.dbl6 at he
      rw [List.countP_cons] at he
      by_cases h : x.m ≠ .n ∧ x.d ≠ .n
      · have h' : (decide (x.m ≠ .n) && decide (x.d ≠ .n)) = true := by simp [h]
        simp only [h', ite_true] at he
        obtain ⟨i1, i2, i3, i4⟩ := ih e (by unfold R6.dbl6; omega)
        rw [show drp (e + 1) (x :: l) = ⟨x.m, .n, x.dark⟩ :: drp e l from ite_eq_left h]
        refine ⟨.drop x i1, ?_, ?_, ?_⟩
        · unfold R6.dbl6 at i2 ⊢
          have h0 : (decide ((⟨x.m, .n, x.dark⟩ : Of).m ≠ .n) && decide ((⟨x.m, .n, x.dark⟩ : Of).d ≠ .n)) = false := by simp
          rw [List.countP_cons, List.countP_cons, h', h0]; simp only [ite_true, Bool.false_eq_true, ite_false]; omega
        · unfold R6.fre6 at i3 ⊢
          rw [List.countP_cons, List.countP_cons, i3]; simp [h.1]
        · simp only [List.map_cons, List.prod_cons, Nat.pow_succ]
          calc p x.m * q .n * ((drp e l).map fun x => p x.m * q x.d).prod * (lo ^ e * lo)
              = p x.m * q .n * lo * (((drp e l).map fun x => p x.m * q x.d).prod * lo ^ e) := by ac_rfl
            _ ≤ p x.m * q .n * q x.d * ((l.map fun x => p x.m * q x.d).prod * q .n ^ e) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ (hlo _)) i4
            _ = _ := by ac_rfl
      · have h' : (decide (x.m ≠ .n) && decide (x.d ≠ .n)) = false := by simpa using h
        simp only [h'] at he
        obtain ⟨i1, i2, i3, i4⟩ := ih (e + 1) (by unfold R6.dbl6; simpa using he)
        rw [show drp (e + 1) (x :: l) = x :: drp (e + 1) l from ite_eq_right h]
        refine ⟨.same x i1, ?_, ?_, ?_⟩
        · unfold R6.dbl6 at i2 ⊢
          rw [List.countP_cons, List.countP_cons, h']; simp only [Bool.false_eq_true, ite_false]; omega
        · unfold R6.fre6 at i3 ⊢
          rw [List.countP_cons, List.countP_cons, i3]
        · simp only [List.map_cons, List.prod_cons]
          rw [Nat.mul_assoc (p x.m * q x.d), Nat.mul_assoc (p x.m * q x.d)]
          exact Nat.mul_le_mul_left _ i4

theorem bad_num1 (e : Nat) (he : 1 ≤ e) : 32 * 1000 ^ e ≤ (32 + 3 * 2 ^ e) * 860 ^ e := by
  obtain ⟨d, rfl⟩ : ∃ d, e = d + 1 := ⟨e - 1, by omega⟩
  clear he
  cases d with
  | zero => decide
  | succ d =>
    induction d with
    | zero => decide
    | succ d ih =>
      have h2 : 4 ≤ 2 ^ (d + 1 + 1) := Nat.le_trans (by decide) (Nat.pow_le_pow_right (n := 2) (i := 2) (by decide) (by omega))
      rw [Nat.pow_succ 1000, Nat.pow_succ 860, Nat.pow_succ 2]
      generalize 2 ^ (d + 1 + 1) = x at *
      calc _ = 32 * 1000 ^ (d + 1 + 1) * 1000 := by rw [Nat.mul_assoc]
        _ ≤ (32 + 3 * x) * 860 ^ (d + 1 + 1) * 1000 := Nat.mul_le_mul_right _ ih
        _ = ((32 + 3 * x) * 1000) * 860 ^ (d + 1 + 1) := by ac_rfl
        _ ≤ ((32 + 3 * (x * 2)) * 860) * 860 ^ (d + 1 + 1) := Nat.mul_le_mul_right _ (by omega)
        _ = _ := by ac_rfl

theorem bad_num2 (e : Nat) (he : 1 ≤ e) : 16 * 64 ^ e ≤ (16 + 3 * 2 ^ e) * 49 ^ e := by
  obtain ⟨d, rfl⟩ : ∃ d, e = d + 1 := ⟨e - 1, by omega⟩
  clear he
  cases d with
  | zero => decide
  | succ d =>
    induction d with
    | zero => decide
    | succ d ih =>
      have h2 : 4 ≤ 2 ^ (d + 1 + 1) := Nat.le_trans (by decide) (Nat.pow_le_pow_right (n := 2) (i := 2) (by decide) (by omega))
      rw [Nat.pow_succ 64, Nat.pow_succ 49, Nat.pow_succ 2]
      generalize 2 ^ (d + 1 + 1) = x at *
      calc _ = 16 * 64 ^ (d + 1 + 1) * 64 := by rw [Nat.mul_assoc]
        _ ≤ (16 + 3 * x) * 49 ^ (d + 1 + 1) * 64 := Nat.mul_le_mul_right _ ih
        _ = ((16 + 3 * x) * 64) * 49 ^ (d + 1 + 1) := by ac_rfl
        _ ≤ ((16 + 3 * (x * 2)) * 49) * 49 ^ (d + 1 + 1) := Nat.mul_le_mul_right _ (by omega)
        _ = _ := by ac_rfl

end Chess.R5.T.Typ
