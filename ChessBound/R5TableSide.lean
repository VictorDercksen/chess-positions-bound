import ChessBound.R5TableKer
/-!
# Table of constants, part 5: letters of one side

The letters of one side are counted square by square, with a state (numbers of queens, rooks, knights, bishops of both colors, cut
off where every further man is promoted) and one digit per number of promoted men. The result is compared with `cf` and `wf`.
-/

namespace Chess.R5.T
open Count
set_option linter.constructorNameAsVariable false

/-! ## The count on classes and colors -/

abbrev Cz := (Fl × Bool) × Kind

/-- Promoted men on top of a state. -/
def exS (q r n d l : Nat) (z : List Cz) : Nat :=
  (q + z.countP (fun y => decide (y.2 = .queen)) - 1) + (r + z.countP (fun y => decide (y.2 = .rook)) - 2) +
  (n + z.countP (fun y => decide (y.2 = .knight)) - 2) + (d + z.countP (fun y => decide (y.2 = .bishop) && y.1.2) - 1) +
  (l + z.countP (fun y => decide (y.2 = .bishop) && !y.1.2) - 1)

def hc (z : List Cz) : Nat := z.countP fun y => hits y.1.1 y.2

/-- Letters for the squares `L` with at most `c` attackers and at most `E` promoted men. -/
def WW (c E : Nat) (L : List (Fl × Bool)) : Nat :=
  S (pi (L.map fun _ => K4)) fun u => if hc (L.zip u) ≤ c ∧ exS 0 0 0 0 0 (L.zip u) ≤ E then 1 else 0

theorem ite_iff {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) : (if p then 1 else 0) = if q then 1 else 0 := by
  by_cases hp : p
  · rw [ite_eq_left hp, ite_eq_left (h.1 hp)]
  · rw [ite_eq_right hp, ite_eq_right (fun hq => hp (h.2 hq))]

theorem hc_perm {z z' : List Cz} (h : z.Perm z') : hc z = hc z' := h.countP_eq _
theorem exS_perm (q r n d l : Nat) {z z' : List Cz} (h : z.Perm z') : exS q r n d l z = exS q r n d l z' := by
  unfold exS; simp only [h.countP_eq]

theorem WW_perm (c E : Nat) {L L' : List (Fl × Bool)} (h : L.Perm L') : WW c E L = WW c E L' :=
  S_word_perm K4 h (fun z => if hc z ≤ c ∧ exS 0 0 0 0 0 z ≤ E then 1 else 0) fun z z' h => by
    rw [hc_perm h, exS_perm _ _ _ _ _ h]

/-- Replacing the squares by others with the same value for every choice of the letters. -/
theorem S_word_map {α β : Type} (g : α → β) (L : List α) (F : List (α × Kind) → Nat) (F' : List (β × Kind) → Nat)
    (h : ∀ u ∈ pi (L.map fun _ => K4), F (L.zip u) = F' ((L.zip u).map fun y => (g y.1, y.2))) :
    S (pi (L.map fun _ => K4)) (fun u => F (L.zip u)) = S (pi ((L.map g).map fun _ => K4)) fun u => F' ((L.map g).zip u) := by
  rw [List.map_map]
  apply S_congr; intro u hu
  rw [h u hu]; congr 1
  rw [List.zip_map_left]; rfl

theorem wm_WW (E : Nat) (X : List Of) : wm E X = WW 1 E (X.map fun x => (x.d, x.dark)) := by
  unfold wm WW
  apply S_word_map (fun x : Of => (x.d, x.dark)) X
    (fun z => if z.countP (fun y => hits y.1.d y.2) ≤ 1 ∧ ex1 z ≤ E then 1 else 0)
    (fun z => if hc z ≤ 1 ∧ exS 0 0 0 0 0 z ≤ E then 1 else 0)
  intro u _
  apply ite_iff
  simp only [hc, exS, ex1, List.countP_map, Function.comp_def, Nat.zero_add]

theorem wdx_WW (E : Nat) (X : List Of) : wdx E X = WW 0 E (X.map fun x => (x.m, x.dark)) := by
  unfold wdx WW
  apply S_word_map (fun x : Of => (x.m, x.dark)) X (fun z => if noh z = true ∧ ex1 z ≤ E then 1 else 0)
    (fun z => if hc z ≤ 0 ∧ exS 0 0 0 0 0 z ≤ E then 1 else 0)
  intro u _
  have : noh (X.zip u) = true ↔ hc ((X.zip u).map fun y => ((y.1.m, y.1.dark), y.2)) ≤ 0 := by
    unfold noh hc
    rw [List.countP_map, Nat.le_zero, List.countP_eq_zero, List.all_eq_true]
    simp
  apply ite_iff
  rw [this]
  simp only [exS, ex1, List.countP_map, Function.comp_def, Nat.zero_add]

theorem exS_flip (z : List Cz) : exS 0 0 0 0 0 z = exS 0 0 0 0 0 (z.map fun y => ((y.1.1, !y.1.2), y.2)) := by
  have e1 : ∀ k, (z.map fun y => ((y.1.1, !y.1.2), y.2)).countP (fun y => decide (y.2 = k)) =
      z.countP fun y => decide (y.2 = k) := fun k => by rw [List.countP_map]; rfl
  have e2 : (z.map fun y => ((y.1.1, !y.1.2), y.2)).countP (fun y => decide (y.2 = .bishop) && y.1.2) =
      z.countP fun y => decide (y.2 = .bishop) && !y.1.2 := by rw [List.countP_map]; rfl
  have e3 : (z.map fun y => ((y.1.1, !y.1.2), y.2)).countP (fun y => decide (y.2 = .bishop) && !y.1.2) =
      z.countP fun y => decide (y.2 = .bishop) && y.1.2 := by
    rw [List.countP_map]; congr 1; funext y; simp
  unfold exS; rw [e1, e1, e1, e2, e3]; omega

/-- Exchange of the two colors. -/
theorem WW_flip (c E : Nat) (L : List (Fl × Bool)) : WW c E L = WW c E (L.map fun x => (x.1, !x.2)) := by
  unfold WW
  apply S_word_map (fun x : Fl × Bool => (x.1, !x.2)) L (fun z => if hc z ≤ c ∧ exS 0 0 0 0 0 z ≤ E then 1 else 0)
    (fun z => if hc z ≤ c ∧ exS 0 0 0 0 0 z ≤ E then 1 else 0)
  intro u _
  have := exS_flip (L.zip u)
  apply ite_iff
  rw [← this]
  simp only [hc, List.countP_map, Function.comp_def]

/-- Without attackers the color of a diagonal square is without influence. -/
theorem WW_diag (E : Nat) (L : List (Fl × Bool)) :
    WW 0 E L = WW 0 E (L.map fun x => (x.1, if x.1 = .g then false else x.2)) := by
  unfold WW
  apply S_word_map (fun x : Fl × Bool => (x.1, if x.1 = .g then false else x.2)) L
    (fun z => if hc z ≤ 0 ∧ exS 0 0 0 0 0 z ≤ E then 1 else 0) (fun z => if hc z ≤ 0 ∧ exS 0 0 0 0 0 z ≤ E then 1 else 0)
  intro u _
  have h1 : hc ((L.zip u).map fun y => ((y.1.1, if y.1.1 = .g then false else y.1.2), y.2)) = hc (L.zip u) := by
    simp only [hc, List.countP_map, Function.comp_def]
  rw [h1]
  by_cases h : hc (L.zip u) ≤ 0
  · have h2 : exS 0 0 0 0 0 (L.zip u) =
        exS 0 0 0 0 0 ((L.zip u).map fun y => ((y.1.1, if y.1.1 = .g then false else y.1.2), y.2)) := by
      simp only [exS, List.countP_map, Function.comp_def]
      have h3 : ∀ y ∈ L.zip u, ¬ hits y.1.1 y.2 = true := by
        rw [Nat.le_zero] at h; exact List.countP_eq_zero.1 h
      have h4 : ∀ y ∈ L.zip u, y.2 = .bishop → y.1.1 ≠ .g := by
        intro y hy h5 h6; apply h3 y hy; rw [h5, h6]; rfl
      congr 1
      · congr 3
        apply List.countP_congr; intro y hy
        by_cases h5 : y.2 = .bishop
        · simp [h4 y hy h5]
        · simp [h5]
      · congr 2
        apply List.countP_congr; intro y hy
        by_cases h5 : y.2 = .bishop
        · simp [h4 y hy h5]
        · simp [h5]
    rw [h2]
  · simp only [h, false_and]

/-- More than 15 men have more than 8 promoted men. -/
theorem WW_large (c E : Nat) (hE : E ≤ 8) (L : List (Fl × Bool)) (h : 16 ≤ L.length) : WW c E L = 0 := by
  unfold WW
  apply S_eq_zero; intro u hu
  apply ite_eq_right
  rintro ⟨h1, h2⟩
  clear h1
  have hl : u.length = L.length := by simpa using length_of_mem_pi hu
  have hm : ∀ k ∈ u, k ∈ K4 := by
    clear h h2 hl
    induction L generalizing u with
    | nil => simp [pi] at hu; subst hu; intro k hk; cases hk
    | cons x L ih =>
      simp only [List.map_cons, pi, List.mem_flatMap, List.mem_map] at hu
      obtain ⟨a, ha, w, hw, rfl⟩ := hu
      intro k hk
      rcases List.mem_cons.1 hk with rfl | hk
      · exact ha
      · exact ih w hw k hk
  have key : ∀ z : List Cz, (∀ y ∈ z, y.2 ∈ K4) → z.length ≤ exS 0 0 0 0 0 z + 7 := by
    intro z hz
    have : z.length = z.countP (fun y => decide (y.2 = .queen)) + z.countP (fun y => decide (y.2 = .rook)) +
        z.countP (fun y => decide (y.2 = .knight)) + z.countP (fun y => decide (y.2 = .bishop) && y.1.2) +
        z.countP (fun y => decide (y.2 = .bishop) && !y.1.2) := by
      induction z with
      | nil => rfl
      | cons y z ih =>
        have h1 := hz y List.mem_cons_self
        have h2 := ih fun w hw => hz w (List.mem_cons_of_mem _ hw)
        simp only [List.countP_cons, List.length_cons]
        obtain ⟨⟨f, b⟩, k⟩ := y
        simp only [K4, List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with h1 | h1 | h1 | h1 <;> subst h1 <;> cases b <;> simp <;> omega
    unfold exS; omega
  have := key (L.zip u) fun y hy => hm _ (List.of_mem_zip hy).2
  rw [List.length_zip, hl] at this
  omega

/-! ## Generating function with a state -/

abbrev Fn := Nat → Nat → Nat → Nat → Nat → Nat → Nat

/-- Base of the digits for the numbers of promoted men. -/
def xb : Nat := 2 ^ 32

noncomputable def htm (f : Fl) (k : Kind) (c : Nat) (g : Nat → Nat) : Nat := Bool.rec (g c) (Nat.rec 0 (fun c' _ => g c') c) (hits f k)
noncomputable def inc (b : Bool) (y z : Nat) : Nat := Bool.rec (Nat.mul xb z) y b

/-- One more square. -/
noncomputable def stepS (x : Fl × Bool) (G : Fn) : Fn := fun c q r n d l =>
  Nat.add (htm x.1 .knight c fun c => inc (Nat.blt n 2) (G c q r (n + 1) d l) (G c q r n d l))
    (Nat.add (htm x.1 .bishop c fun c => Bool.rec (inc (Nat.blt l 1) (G c q r n d (l + 1)) (G c q r n d l))
        (inc (Nat.blt d 1) (G c q r n (d + 1) l) (G c q r n d l)) x.2)
      (Nat.add (htm x.1 .rook c fun c => inc (Nat.blt r 2) (G c q (r + 1) n d l) (G c q r n d l))
        (htm x.1 .queen c fun c => inc (Nat.blt q 1) (G c (q + 1) r n d l) (G c q r n d l))))

noncomputable def GF : List (Fl × Bool) → Fn
  | [] => fun _ _ _ _ _ _ => 1
  | x :: L => stepS x (GF L)

theorem hc_cons (y : Cz) (z : List Cz) : hc (y :: z) = hc z + if hits y.1.1 y.2 = true then 1 else 0 := List.countP_cons

theorem htm_eq (f : Fl) (k : Kind) (c : Nat) (l : List (List Kind)) (z : List Kind → List Cz) (b : Bool) (φ : List Cz → Nat) :
    htm f k c (fun c => S l fun u => if hc (z u) ≤ c then φ (z u) else 0) =
      S l fun u => if hc (((f, b), k) :: z u) ≤ c then φ (z u) else 0 := by
  unfold htm
  cases h : hits f k with
  | false =>
    apply S_congr; intro u _
    rw [show hc (((f, b), k) :: z u) = hc (z u) by rw [hc_cons]; simp [h]]
  | true =>
    cases c with
    | zero =>
      show 0 = _
      symm; apply S_eq_zero; intro u _
      apply ite_eq_right
      rw [show hc (((f, b), k) :: z u) = hc (z u) + 1 by rw [hc_cons]; simp [h]]; omega
    | succ c =>
      apply S_congr; intro u _
      rw [show hc (((f, b), k) :: z u) = hc (z u) + 1 by rw [hc_cons]; simp [h]]
      by_cases h1 : hc (z u) ≤ c
      · rw [ite_eq_left (by omega : hc (z u) + 1 ≤ c + 1)]; exact ite_eq_left h1
      · rw [ite_eq_right (by omega : ¬ hc (z u) + 1 ≤ c + 1)]; exact ite_eq_right h1

theorem inc_eq (b : Bool) (l : List (List Kind)) (c : Nat) (z : List Kind → List Cz) (A Z : Nat) (e1 e2 : List Cz → Nat)
    (hA : b = true → A = S l fun u => if hc (z u) ≤ c then xb ^ e1 (z u) else 0)
    (hZ : Z = S l fun u => if hc (z u) ≤ c then xb ^ e2 (z u) else 0) :
    inc b A Z = S l fun u => if hc (z u) ≤ c then xb ^ (if b = true then e1 (z u) else e2 (z u) + 1) else 0 := by
  cases b with
  | true => exact hA rfl
  | false =>
    show xb * _ = _
    rw [hZ, ← S_mul_left]
    apply S_congr; intro u _
    split
    · simp only [Bool.false_eq_true, ite_false]; rw [Nat.pow_succ, Nat.mul_comm]
    · rfl

theorem exS_N {q r n d l : Nat} (hn : n ≤ 2) (x : Fl × Bool) (z : List Cz) :
    (if Nat.blt n 2 = true then exS q r (n + 1) d l z else exS q r n d l z + 1) = exS q r n d l ((x, .knight) :: z) := by
  by_cases h : n < 2 <;> simp [exS, h] <;> omega
theorem exS_R {q r n d l : Nat} (hr : r ≤ 2) (x : Fl × Bool) (z : List Cz) :
    (if Nat.blt r 2 = true then exS q (r + 1) n d l z else exS q r n d l z + 1) = exS q r n d l ((x, .rook) :: z) := by
  by_cases h : r < 2 <;> simp [exS, h] <;> omega
theorem exS_Q {q r n d l : Nat} (hq : q ≤ 1) (x : Fl × Bool) (z : List Cz) :
    (if Nat.blt q 1 = true then exS (q + 1) r n d l z else exS q r n d l z + 1) = exS q r n d l ((x, .queen) :: z) := by
  by_cases h : q < 1 <;> simp [exS, h] <;> omega
theorem exS_D {q r n d l : Nat} (hd : d ≤ 1) (f : Fl) (z : List Cz) :
    (if Nat.blt d 1 = true then exS q r n (d + 1) l z else exS q r n d l z + 1) = exS q r n d l (((f, true), .bishop) :: z) := by
  by_cases h : d < 1 <;> simp [exS, h] <;> omega
theorem exS_L {q r n d l : Nat} (hl : l ≤ 1) (f : Fl) (z : List Cz) :
    (if Nat.blt l 1 = true then exS q r n d (l + 1) z else exS q r n d l z + 1) = exS q r n d l (((f, false), .bishop) :: z) := by
  by_cases h : l < 1 <;> simp [exS, h] <;> omega

theorem GF_eq (L : List (Fl × Bool)) : ∀ c q r n d l, q ≤ 1 → r ≤ 2 → n ≤ 2 → d ≤ 1 → l ≤ 1 →
    GF L c q r n d l = S (pi (L.map fun _ => K4)) fun u => if hc (L.zip u) ≤ c then xb ^ exS q r n d l (L.zip u) else 0 := by
  induction L with
  | nil =>
    intro c q r n d l hq hr hn hd hl
    simp only [GF, List.map_nil, S_pi_nil, List.zip_nil_left, hc, List.countP_nil, Nat.zero_le, ite_true, exS]
    rw [show q + 0 - 1 + (r + 0 - 2) + (n + 0 - 2) + (d + 0 - 1) + (l + 0 - 1) = 0 by omega]; rfl
  | cons x L ih =>
    intro c q r n d l hq hr hn hd hl
    obtain ⟨f, b⟩ := x
    rw [List.map_cons, S_pi_cons]
    simp only [List.zip_cons_cons]
    unfold GF stepS K4
    simp only [S_cons, S_nil, Nat.add_zero]
    have tail : ∀ (k : Kind) (g : Nat → Nat) (e : List Cz → Nat),
        (∀ c, g c = S (pi (L.map fun _ => [Kind.knight, .bishop, .rook, .queen])) fun u =>
          if hc (L.zip u) ≤ c then xb ^ e (L.zip u) else 0) →
        (∀ z, e z = exS q r n d l (((f, b), k) :: z)) →
        htm f k c g = S (pi (L.map fun _ => [Kind.knight, .bishop, .rook, .queen])) fun u =>
          if hc (((f, b), k) :: L.zip u) ≤ c then xb ^ exS q r n d l (((f, b), k) :: L.zip u) else 0 := by
      intro k g e h1 h2
      rw [show g = fun c => _ from funext h1, htm_eq f k c _ (fun u => L.zip u) b fun z => xb ^ e z]
      simp only [h2]
    have base := fun c => ih c q r n d l hq hr hn hd hl
    congr 1
    · exact tail .knight _ _ (fun c => inc_eq _ _ c (fun u => L.zip u) _ _ (exS q r (n + 1) d l) (exS q r n d l)
        (fun h => ih c q r (n + 1) d l hq hr (by rw [Nat.blt_eq] at h; omega) hd hl) (base c)) (exS_N hn (f, b))
    congr 1
    · cases b with
      | false => exact tail .bishop _ _ (fun c => inc_eq _ _ c (fun u => L.zip u) _ _ (exS q r n d (l + 1)) (exS q r n d l)
          (fun h => ih c q r n d (l + 1) hq hr hn hd (by rw [Nat.blt_eq] at h; omega)) (base c)) (exS_L hl f)
      | true => exact tail .bishop _ _ (fun c => inc_eq _ _ c (fun u => L.zip u) _ _ (exS q r n (d + 1) l) (exS q r n d l)
          (fun h => ih c q r n (d + 1) l hq hr hn (by rw [Nat.blt_eq] at h; omega) hl) (base c)) (exS_D hd f)
    congr 1
    · exact tail .rook _ _ (fun c => inc_eq _ _ c (fun u => L.zip u) _ _ (exS q (r + 1) n d l) (exS q r n d l)
        (fun h => ih c q (r + 1) n d l hq (by rw [Nat.blt_eq] at h; omega) hn hd hl) (base c)) (exS_R hr (f, b))
    · exact tail .queen _ _ (fun c => inc_eq _ _ c (fun u => L.zip u) _ _ (exS (q + 1) r n d l) (exS q r n d l)
        (fun h => ih c (q + 1) r n d l (by rw [Nat.blt_eq] at h; omega) hr hn hd hl) (base c)) (exS_Q hq (f, b))

theorem S_pi_K4 (L : List (Fl × Bool)) : S (pi (L.map fun _ => K4)) (fun _ => 1) = 4 ^ L.length := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    rw [List.map_cons, S_pi_cons]; simp only [ih]
    rw [S_const, List.length_cons, Nat.pow_succ, Nat.mul_comm]; rfl

theorem exS_le (z : List Cz) : exS 0 0 0 0 0 z ≤ z.length := by
  have : z.countP (fun y => decide (y.2 = .queen)) + z.countP (fun y => decide (y.2 = .rook)) +
        z.countP (fun y => decide (y.2 = .knight)) + z.countP (fun y => decide (y.2 = .bishop) && y.1.2) +
        z.countP (fun y => decide (y.2 = .bishop) && !y.1.2) ≤ z.length := by
    induction z with
    | nil => exact Nat.le_refl _
    | cons y z ih =>
      simp only [List.countP_cons, List.length_cons]
      obtain ⟨⟨f, b⟩, k⟩ := y
      cases k <;> cases b <;> simp <;> omega
  unfold exS; omega

/-- For at most 15 squares the digits of `GF` count the letters by the number of promoted men. -/
theorem GF_digits (c : Nat) (L : List (Fl × Bool)) (h : L.length ≤ 15) :
    GF L c 0 0 0 0 0 < xb ^ 16 ∧ ∀ E, WW c E L = S (List.range (E + 1)) fun e => GF L c 0 0 0 0 0 / xb ^ e % xb := by
  have hB : S (pi (L.map fun _ => K4)) (fun u => if hc (L.zip u) ≤ c then 1 else 0) < xb := by
    refine Nat.lt_of_le_of_lt (S_mono (g := fun _ => 1) fun u _ => by split <;> omega) ?_
    rw [S_pi_K4]
    exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) h) (by decide)
  have e1 : GF L c 0 0 0 0 0 = S (pi (L.map fun _ => K4)) fun u => (if hc (L.zip u) ≤ c then 1 else 0) * xb ^ exS 0 0 0 0 0 (L.zip u) := by
    rw [GF_eq L c 0 0 0 0 0 (by omega) (by omega) (by omega) (by omega) (by omega)]
    apply S_congr; intro u _; split
    · rw [Nat.one_mul]
    · rw [Nat.zero_mul]
  rw [e1]
  constructor
  · have := S_lt_pow (pi (L.map fun _ => K4)) (fun u => if hc (L.zip u) ≤ c then 1 else 0) (fun u => exS 0 0 0 0 0 (L.zip u)) xb 16 hB
    refine Nat.lt_of_le_of_lt (Nat.le_of_eq (S_congr fun u hu => ?_)) this
    have h1 := exS_le (L.zip u)
    have h2 : u.length = L.length := by simpa using length_of_mem_pi hu
    have h3 : exS 0 0 0 0 0 (L.zip u) < 16 := by rw [List.length_zip, h2] at h1; omega
    exact (ite_eq_left h3).symm
  · intro E
    simp only [S_digit _ _ _ _ _ hB]
    unfold WW
    rw [S_comm]
    apply S_congr; intro u _
    rw [S_ite_eq (List.range (E + 1)) List.nodup_range (exS 0 0 0 0 0 (L.zip u)) fun _ => if hc (L.zip u) ≤ c then 1 else 0]
    simp only [List.mem_range]
    by_cases h1 : hc (L.zip u) ≤ c <;> by_cases h2 : exS 0 0 0 0 0 (L.zip u) ≤ E
    · rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left (by omega), ite_eq_left h1]
    · rw [ite_eq_right (fun h => h2 h.2), ite_eq_right (by omega)]
    · rw [ite_eq_right (fun h => h1 h.1), ite_eq_right h1]; simp
    · rw [ite_eq_right (fun h => h1 h.1), ite_eq_right h1]; simp

end Chess.R5.T
