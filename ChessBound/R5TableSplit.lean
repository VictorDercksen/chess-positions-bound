import ChessBound.R5Geo
import ChessBound.CountLVFast
/-!
# Table of constants, part 1: the officers are split between the two sides

`NN` is a sum over all ways to give a part `X` of the officers to `M` and the rest `Y` to `D`. For every way the letters of the
two sides are counted by `wm` and `wdx`. Nothing depends on the order of the officers.
-/

namespace Chess.R5.T
open Count

/-! ## Splitting a list in two -/

/-- All ways to split a list in two. -/
def spl {α : Type} : List α → List (List α × List α)
  | [] => [([], [])]
  | x :: l => (spl l).map (fun p => (x :: p.1, p.2)) ++ (spl l).map (fun p => (p.1, x :: p.2))

theorem S_spl_cons {α : Type} (x : α) (l : List α) (H : List α → List α → Nat) :
    S (spl (x :: l)) (fun p => H p.1 p.2) = S (spl l) (fun p => H (x :: p.1) p.2 + H p.1 (x :: p.2)) := by
  simp only [spl, S_append, S_map, S_add]

theorem spl_countP {α : Type} (q : α → Bool) {l : List α} {p : List α × List α} (h : p ∈ spl l) :
    p.1.countP q + p.2.countP q = l.countP q := by
  induction l generalizing p with
  | nil => simp [spl] at h; subst h; rfl
  | cons x l ih =>
    simp only [spl, List.mem_append, List.mem_map] at h
    rcases h with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
    · have := ih hr; simp only [List.countP_cons]; omega
    · have := ih hr; simp only [List.countP_cons]; omega

theorem spl_mem {α : Type} {l : List α} {p : List α × List α} (h : p ∈ spl l) :
    (∀ x ∈ p.1, x ∈ l) ∧ (∀ x ∈ p.2, x ∈ l) := by
  induction l generalizing p with
  | nil => simp [spl] at h; subst h; simp
  | cons x l ih =>
    simp only [spl, List.mem_append, List.mem_map] at h
    rcases h with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
    · have := ih hr
      exact ⟨fun y hy => by
        rcases List.mem_cons.1 hy with rfl | hy
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (this.1 y hy), fun y hy => List.mem_cons_of_mem _ (this.2 y hy)⟩
    · have := ih hr
      exact ⟨fun y hy => List.mem_cons_of_mem _ (this.1 y hy), fun y hy => by
        rcases List.mem_cons.1 hy with rfl | hy
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (this.2 y hy)⟩

theorem spl_length {α : Type} {l : List α} {p : List α × List α} (h : p ∈ spl l) :
    p.1.length + p.2.length = l.length := by
  have := spl_countP (fun _ => true) h
  simpa using this

theorem S_spl_map {α β : Type} (g : α → β) (l : List α) (H : List β → List β → Nat) :
    S (spl (l.map g)) (fun p => H p.1 p.2) = S (spl l) fun p => H (p.1.map g) (p.2.map g) := by
  induction l generalizing H with
  | nil => rfl
  | cons x l ih =>
    rw [List.map_cons, S_spl_cons, S_spl_cons x l fun a b => H (a.map g) (b.map g)]
    exact ih fun a b => H (g x :: a) b + H a (g x :: b)

/-- The order of the list does not matter. -/
theorem S_spl_perm {α : Type} {l l' : List α} (h : l.Perm l') (H : List α → List α → Nat)
    (hH : ∀ X X' Y Y', X.Perm X' → Y.Perm Y' → H X Y = H X' Y') :
    S (spl l) (fun p => H p.1 p.2) = S (spl l') fun p => H p.1 p.2 := by
  induction h generalizing H with
  | nil => rfl
  | cons x _ ih =>
    rw [S_spl_cons, S_spl_cons]
    exact ih (fun a b => H (x :: a) b + H a (x :: b)) fun X X' Y Y' h1 h2 => by
      rw [hH _ _ _ _ (h1.cons x) h2, hH _ _ _ _ h1 (h2.cons x)]
  | swap x y l =>
    rw [S_spl_cons y (x :: l) H, S_spl_cons x (y :: l) H]
    rw [S_spl_cons x l fun a b => H (y :: a) b + H a (y :: b), S_spl_cons y l fun a b => H (x :: a) b + H a (x :: b)]
    apply S_congr; intro p _
    rw [hH _ _ _ _ (List.Perm.swap x y p.1) (List.Perm.refl _), hH _ _ _ _ (List.Perm.refl _) (List.Perm.swap x y p.2)]
    omega
  | trans _ _ ih1 ih2 => rw [ih1 H hH, ih2 H hH]

/-! ## Sums over words -/

theorem S_word_perm {α β : Type} (K : List β) {l l' : List α} (h : l.Perm l') (F : List (α × β) → Nat)
    (hF : ∀ z z', z.Perm z' → F z = F z') :
    S (pi (l.map fun _ => K)) (fun u => F (l.zip u)) = S (pi (l'.map fun _ => K)) fun u => F (l'.zip u) := by
  induction h generalizing F with
  | nil => rfl
  | cons x _ ih =>
    simp only [List.map_cons, S_pi_cons, List.zip_cons_cons]
    apply S_congr; intro k _
    exact ih (fun z => F ((x, k) :: z)) fun z z' h => hF _ _ (h.cons _)
  | swap x y l =>
    simp only [List.map_cons, S_pi_cons, List.zip_cons_cons]
    rw [S_comm]
    apply S_congr; intro k _; apply S_congr; intro k' _; apply S_congr; intro u _
    exact hF _ _ (List.Perm.swap _ _ _)
  | trans _ _ ih1 ih2 => rw [ih1 F hF, ih2 F hF]

/-! ## The letters of one side -/

def K4 : List Kind := [.knight, .bishop, .rook, .queen]

theorem Lt_eq : Lt = K4.map (Piece.mk .white) ++ K4.map (Piece.mk .black) := rfl

/-- The men of color `c`. -/
def sd (c : Color) (z : List (Of × Piece)) : List (Of × Kind) :=
  z.filterMap fun y => if y.2.color = c then some (y.1, y.2.kind) else none

theorem S_split (l : List Of) (G : List (Of × Kind) → List (Of × Kind) → Nat) :
    S (pi (l.map fun _ => Lt)) (fun τ => G (sd .white (l.zip τ)) (sd .black (l.zip τ))) =
      S (spl l) fun p => S (pi (p.1.map fun _ => K4)) fun u => S (pi (p.2.map fun _ => K4)) fun v =>
        G (p.1.zip u) (p.2.zip v) := by
  induction l generalizing G with
  | nil => simp [spl, sd]
  | cons x l ih =>
    rw [List.map_cons, S_pi_cons, Lt_eq, S_append, S_map, S_map]
    rw [S_spl_cons x l fun X Y => S (pi (X.map fun _ => K4)) fun u => S (pi (Y.map fun _ => K4)) fun v =>
        G (X.zip u) (Y.zip v), S_add]
    rw [← Lt_eq]
    congr 1
    · have : ∀ k : Kind, S (pi (l.map fun _ => Lt)) (fun w => G (sd .white ((x :: l).zip (⟨.white, k⟩ :: w)))
          (sd .black ((x :: l).zip (⟨.white, k⟩ :: w)))) = S (spl l) fun p => S (pi (p.1.map fun _ => K4)) fun u =>
          S (pi (p.2.map fun _ => K4)) fun v => G ((x, k) :: p.1.zip u) (p.2.zip v) := fun k =>
        ih fun a b => G ((x, k) :: a) b
      rw [S_congr fun k _ => this k, S_comm]
      apply S_congr; intro p _
      rw [List.map_cons, S_pi_cons]; rfl
    · have : ∀ k : Kind, S (pi (l.map fun _ => Lt)) (fun w => G (sd .white ((x :: l).zip (⟨.black, k⟩ :: w)))
          (sd .black ((x :: l).zip (⟨.black, k⟩ :: w)))) = S (spl l) fun p => S (pi (p.1.map fun _ => K4)) fun u =>
          S (pi (p.2.map fun _ => K4)) fun v => G (p.1.zip u) ((x, k) :: p.2.zip v) := fun k =>
        ih fun a b => G a ((x, k) :: b)
      rw [S_congr fun k _ => this k, S_comm]
      apply S_congr; intro p _
      rw [S_comm]
      apply S_congr; intro u _
      rw [List.map_cons, S_pi_cons]; rfl

/-- Promoted men of one side. -/
def ex1 (z : List (Of × Kind)) : Nat :=
  (z.countP (fun y => decide (y.2 = .queen)) - 1) + (z.countP (fun y => decide (y.2 = .rook)) - 2) +
  (z.countP (fun y => decide (y.2 = .knight)) - 2) + (z.countP (fun y => decide (y.2 = .bishop) && y.1.dark) - 1) +
  (z.countP (fun y => decide (y.2 = .bishop) && !y.1.dark) - 1)

theorem sd_countP (c : Color) (q : Of → Kind → Bool) (z : List (Of × Piece)) :
    (sd c z).countP (fun y => q y.1 y.2) = z.countP fun y => decide (y.2.color = c) && q y.1 y.2.kind := by
  induction z with
  | nil => rfl
  | cons y z ih =>
    unfold sd at ih ⊢
    rw [List.filterMap_cons, List.countP_cons, ← ih]
    by_cases h : y.2.color = c
    · simp [h, List.countP_cons]
    · simp [h]

theorem exL_sd (c : Color) (z : List (Of × Piece)) : exL c z = ex1 (sd c z) := by
  have hk : ∀ k : Kind, z.countP (fun y => decide (y.2 = ⟨c, k⟩)) = (sd c z).countP fun y => decide (y.2 = k) := by
    intro k
    rw [sd_countP c (fun _ k' => decide (k' = k))]
    apply List.countP_congr; intro y _
    obtain ⟨o, ⟨d, k'⟩⟩ := y
    simp
  have hb : ∀ dk : Bool, z.countP (fun y => decide (y.2 = ⟨c, .bishop⟩ ∧ y.1.dark = dk)) =
      (sd c z).countP fun y => decide (y.2 = .bishop) && (y.1.dark == dk) := by
    intro dk
    rw [sd_countP c (fun o k' => decide (k' = .bishop) && (o.dark == dk))]
    apply List.countP_congr; intro y _
    obtain ⟨o, ⟨d, k'⟩⟩ := y
    simp [and_assoc]
  unfold exL ex1
  rw [hk, hk, hk, hb, hb]
  have e : ∀ x : Bool, (x == true) = x ∧ (x == false) = !x := by decide
  simp only [(e _).1, (e _).2]

theorem ex1_perm {z z' : List (Of × Kind)} (h : z.Perm z') : ex1 z = ex1 z' := by
  unfold ex1; simp only [h.countP_eq]

/-- Letters for men of `M`: at most one attacks `D`'s king, at most `E` promoted. -/
def wm (E : Nat) (X : List Of) : Nat :=
  S (pi (X.map fun _ => K4)) fun u =>
    if (X.zip u).countP (fun y => hits y.1.d y.2) ≤ 1 ∧ ex1 (X.zip u) ≤ E then 1 else 0

/-- No man attacks `M`'s king. -/
def noh (z : List (Of × Kind)) : Bool := z.all fun y => !hits y.1.m y.2

/-- Letters for men of `D`: none attacks `M`'s king, at most `E` promoted. -/
def wdx (E : Nat) (Y : List Of) : Nat :=
  S (pi (Y.map fun _ => K4)) fun v => if noh (Y.zip v) = true ∧ ex1 (Y.zip v) ≤ E then 1 else 0

theorem wm_perm (E : Nat) {X X' : List Of} (h : X.Perm X') : wm E X = wm E X' :=
  S_word_perm K4 h (fun z => if z.countP (fun y => hits y.1.d y.2) ≤ 1 ∧ ex1 z ≤ E then 1 else 0) fun z z' h => by
    simp only [h.countP_eq, ex1_perm h]

theorem noh_perm {z z' : List (Of × Kind)} (h : z.Perm z') : noh z = noh z' := by
  unfold noh; exact h.all_eq

theorem wdx_perm (E : Nat) {X X' : List Of} (h : X.Perm X') : wdx E X = wdx E X' :=
  S_word_perm K4 h (fun z => if noh z = true ∧ ex1 z ≤ E then 1 else 0) fun z z' h => by
    simp only [noh_perm h, ex1_perm h]

/-- `NN` as a sum over the splits. `C0` is what the men on the board leave for promoted men. -/
theorem NN_le (a b f : Nat) (l : List Of) (ha : a ≤ 8) (hb : b ≤ 8) :
    NN a b f l ≤ if 2 * a + 2 * b + l.length ≤ 38 + f then
      S (spl l) (fun p => S (pi (p.2.map fun _ => K4)) fun v =>
        if noh (p.2.zip v) = true ∧ ex1 (p.2.zip v) ≤ min (8 - b) (38 + f - (2 * a + 2 * b + l.length)) then
          wm (min (8 - a) (38 + f - (2 * a + 2 * b + l.length) - ex1 (p.2.zip v))) p.1 else 0) else 0 := by
  have key : ∀ τ, okL a b f l τ = true → 2 * a + 2 * b + l.length ≤ 38 + f ∧
      (sd .white (l.zip τ)).countP (fun y => hits y.1.d y.2) ≤ 1 ∧ noh (sd .black (l.zip τ)) = true ∧
      a + ex1 (sd .white (l.zip τ)) ≤ 8 ∧ b + ex1 (sd .black (l.zip τ)) ≤ 8 ∧
      2 * a + 2 * b + l.length + (ex1 (sd .white (l.zip τ)) + ex1 (sd .black (l.zip τ))) ≤ 38 + f := by
    intro τ h
    unfold okL at h
    simp only [Bool.and_eq_true, exL_sd] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    have h2 := Nat.le_of_ble_eq_true h2
    have h3 := Nat.le_of_ble_eq_true h3
    have h4 := Nat.le_of_ble_eq_true h4
    have h5 := Nat.le_of_ble_eq_true h5
    refine ⟨by omega, ?_, ?_, h3, h4, by omega⟩
    · rw [sd_countP .white fun o k => hits o.d k]; exact h2
    · unfold noh
      rw [List.all_eq_true] at h1 ⊢
      intro y hy
      unfold sd at hy
      obtain ⟨w, hw, hw2⟩ := List.mem_filterMap.1 hy
      have := h1 w hw
      split at hw2
      · rename_i hc; cases hw2; simpa [hc] using this
      · cases hw2
  by_cases hn : 2 * a + 2 * b + l.length ≤ 38 + f
  · rw [ite_eq_left hn]
    generalize hC : 38 + f - (2 * a + 2 * b + l.length) = C at *
    let G : List (Of × Kind) → List (Of × Kind) → Nat := fun x y =>
      if x.countP (fun y => hits y.1.d y.2) ≤ 1 ∧ noh y = true ∧ ex1 x ≤ 8 - a ∧ ex1 y ≤ 8 - b ∧ ex1 x + ex1 y ≤ C then 1 else 0
    have h1 : NN a b f l ≤ S (pi (l.map fun _ => Lt)) fun τ => G (sd .white (l.zip τ)) (sd .black (l.zip τ)) := by
      unfold NN; apply S_mono; intro τ _
      apply ite_le_ite
      intro h
      obtain ⟨_, h2, h3, h4, h5, h6⟩ := key τ h
      exact ⟨h2, h3, by omega, by omega, by omega⟩
    refine Nat.le_trans h1 ?_
    rw [S_split]
    apply S_mono; intro p _
    rw [S_comm]
    apply S_mono; intro v _
    by_cases h : noh (p.2.zip v) = true ∧ ex1 (p.2.zip v) ≤ min (8 - b) C
    · rw [ite_eq_left h]
      unfold wm
      apply S_mono; intro u _
      apply ite_le_ite
      rintro ⟨h2, _, h4, h5, h6⟩
      exact ⟨h2, by omega⟩
    · rw [ite_eq_right h, S_eq_zero]; · exact Nat.le_refl _
      intro u _
      apply ite_eq_right
      rintro ⟨_, h3, h4, h5, h6⟩
      exact h ⟨h3, by omega⟩
  · rw [ite_eq_right hn]
    unfold NN
    rw [S_eq_zero]; · exact Nat.le_refl _
    intro τ _
    apply ite_eq_right
    intro h; exact hn (key τ h).1

/-! ## Summation by parts -/

theorem abel {τ : Type} (L : List τ) (q : τ → Bool) (ex : τ → Nat) (w : Nat → Nat) (M : Nat)
    (h : ∀ E ≤ M, S L (fun t => if q t = true ∧ ex t ≤ E then 1 else 0) ≤ S (List.range (E + 1)) w) (ψ : Nat → Nat)
    (hψ : ∀ e, ψ (e + 1) ≤ ψ e) :
    S L (fun t => if q t = true ∧ ex t ≤ M then ψ (ex t) else 0) ≤ S (List.range (M + 1)) fun e => w e * ψ e := by
  induction M generalizing ψ with
  | zero =>
    have h0 := h 0 (Nat.le_refl _)
    have : S L (fun t => if q t = true ∧ ex t ≤ 0 then ψ (ex t) else 0) =
        S L (fun t => if q t = true ∧ ex t ≤ 0 then 1 else 0) * ψ 0 := by
      rw [← S_mul_right]
      apply S_congr; intro t _
      by_cases ht : q t = true ∧ ex t ≤ 0
      · rw [ite_eq_left ht, ite_eq_left ht, show ex t = 0 by omega, Nat.one_mul]
      · rw [ite_eq_right ht, ite_eq_right ht, Nat.zero_mul]
    rw [this]
    simp only [Nat.zero_add] at h0 ⊢
    rw [S_mul_right' w ψ]
    exact Nat.mul_le_mul_right _ h0
  | succ M ih =>
    have mono : ∀ e d, ψ (e + d) ≤ ψ e := by
      intro e d
      induction d with
      | zero => exact Nat.le_refl _
      | succ d ih => exact Nat.le_trans (hψ (e + d)) ih
    have h1 := ih (fun E hE => h E (by omega)) (fun e => ψ e - ψ (M + 1)) fun e => Nat.sub_le_sub_right (hψ e) _
    have h2 := Nat.mul_le_mul_right (ψ (M + 1)) (h (M + 1) (Nat.le_refl _))
    have e1 : S L (fun t => if q t = true ∧ ex t ≤ M + 1 then ψ (ex t) else 0) =
        S L (fun t => if q t = true ∧ ex t ≤ M then ψ (ex t) - ψ (M + 1) else 0) +
        S L (fun t => if q t = true ∧ ex t ≤ M + 1 then 1 else 0) * ψ (M + 1) := by
      rw [← S_mul_right, ← S_add]
      apply S_congr; intro t _
      by_cases ht : q t = true ∧ ex t ≤ M + 1
      · rw [ite_eq_left ht, ite_eq_left ht, Nat.one_mul]
        by_cases ht2 : ex t ≤ M
        · rw [ite_eq_left ⟨ht.1, ht2⟩]
          have := mono (ex t) (M + 1 - ex t)
          rw [show ex t + (M + 1 - ex t) = M + 1 by omega] at this
          omega
        · rw [ite_eq_right (fun h => ht2 h.2), show ex t = M + 1 by omega]; omega
      · rw [ite_eq_right ht, ite_eq_right ht, ite_eq_right (fun h => ht ⟨h.1, by omega⟩)]; omega
    have e2 : S (List.range (M + 1 + 1)) (fun e => w e * ψ e) =
        S (List.range (M + 1)) (fun e => w e * (ψ e - ψ (M + 1))) + S (List.range (M + 1 + 1)) w * ψ (M + 1) := by
      rw [S_range_succ, S_range_succ _ w, Nat.add_mul, ← Nat.add_assoc, ← S_mul_right, ← S_add]
      congr 1
      apply S_congr; intro e he
      rw [List.mem_range] at he
      have := mono e (M + 1 - e)
      rw [show e + (M + 1 - e) = M + 1 by omega] at this
      rw [← Nat.mul_add]; congr 1; omega
    rw [e1, e2]
    exact Nat.add_le_add h1 h2
where
  S_mul_right' (w ψ : Nat → Nat) : S (List.range 1) (fun e => w e * ψ e) = S (List.range 1) w * ψ 0 := by
    simp [List.range_succ]

end Chess.R5.T
