import ChessBound.R5SpecialLocal
/-!
# Boards with a safe king and prescribed contents of some squares

`q g y a` tells whether symbol `a` is allowed on file `g`, rank `y`.
-/

namespace Chess.Count

/-- The file `col` contains allowed symbols only. -/
def okM (q : Nat → Sh → Bool) (col : List Sh) : Prop := ∀ y a, col[y]? = some a → q y a = true

/-- Cell weights with forbidden symbols removed. -/
def msk (q : Nat → Sh → Bool) (w : Nat → Sh → Nat) (y : Nat) (a : Sh) : Nat :=
  if q y a then w y a else 0

theorem wAt_congr (f g : Nat → Sh → Nat) (col : List Sh) (y : Nat)
    (h : ∀ j a, col[j]? = some a → f (y + j) a = g (y + j) a) : wAt f y col = wAt g y col := by
  induction col generalizing y with
  | nil => rfl
  | cons a col ih =>
    have h0 := h 0 a rfl
    rw [Nat.add_zero] at h0
    have h1 := ih (y + 1) (fun j a' hj => by
      have := h (j + 1) a' (by simpa using hj)
      rwa [show y + (j + 1) = y + 1 + j by omega] at this)
    simp only [wAt, h0, h1]

theorem wprod_msk (q : Nat → Sh → Bool) (w : Nat → Sh → Nat) (col : List Sh) (hl : col.length = 8)
    (h : okM q col) : wprod ((List.range 8).map (msk q w)) col = wprod ((List.range 8).map w) col := by
  rw [wprod_range _ _ hl, wprod_range _ _ hl]
  apply wAt_congr
  intro j a hj
  rw [Nat.zero_add]
  unfold msk
  rw [h j a hj, ite_eq_left rfl]

/-! ## Generating functions -/

section
variable (c : Color) (r : Nat) (f : Nat) (δ : Bool) (q : Fin 8 → Nat → Sh → Bool)

def okMs : List (List Sh) → Prop
  | [] => True
  | col :: R => okM (q (gAt f δ (R.length + 1))) col ∧ okMs R

/-- One file beside the king. -/
def fileM (i : Nat) (m : Nat → Sh → Bool) : FP := colF ((List.range 8).map (msk m (cellL c r i)))

/-- The first `n` files of a side. -/
def sideM : Nat → FP
  | 0 => [(.zero, 1)]
  | n + 1 => mulF (fileM c r (n + 1) (q (gAt f δ (n + 1)))) (sideM n)

open Classical in
theorem sideM_ge (n : Nat) (φ : Stat → Nat) :
    S (Side n) (fun R => if okMs f δ q R then sideW c r R * φ (statS R) else 0) ≤
      ev (sideM c r f δ q n) φ := by
  induction n generalizing φ with
  | zero => simp [Side, okMs, sideW, statS, sideM, ev]
  | succ n ih =>
    simp only [Side, List.replicate_succ, S_pi_cons, sideM, fileM, ev_mul, ev_colF]
    apply S_mono; intro col hc
    refine Nat.le_trans ?_ (Nat.mul_le_mul_left _ (ih fun t => φ ((cstat col).add t)))
    rw [← S_mul_left]
    apply S_mono; intro R hR
    have hl : R.length = n := by
      have := length_of_mem_pi hR; simpa using this
    simp only [okMs, hl]
    by_cases h1 : okM (q (gAt f δ (n + 1))) col
    · by_cases h2 : okMs f δ q R
      · rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left h2, wprod_msk _ _ _ (Cols_len hc) h1]
        simp only [sideW, statS, hl]
        exact Nat.le_of_eq (by ac_rfl)
      · rw [ite_eq_right (fun h => h2 h.2)]; exact Nat.zero_le _
    · rw [ite_eq_right (fun h => h1 h.1)]; exact Nat.zero_le _

/-- The king's file. -/
def kingM (m : Nat → Sh → Bool) : FP := (guesses r).flatMap fun g =>
  scale (endK r g.1 g.2) (colF ((List.range 8).map (msk m (kcW r g.1 g.2))))

open Classical in
theorem kingM_ge (hr : r < 8) (m : Nat → Sh → Bool) (φ : Stat → Nat) :
    S Cols (fun col => if okM m col then kingW1 r col * φ (cstat col) else 0) ≤
      ev (kingM r m) φ := by
  unfold kingM
  rw [ev_flatMap]
  simp only [ev_scale, ev_colF, ← S_mul_left]
  rw [S_comm]
  apply S_mono; intro col hc
  by_cases h : okM m col
  · rw [ite_eq_left h]
    have h1 : (dnD r col, upD r col) ∈ guesses r := guess_mem r hr col
    refine Nat.le_trans (Nat.le_of_eq ?_) (S_le_of_mem h1 _)
    simp only [wprod_msk _ _ _ (Cols_len hc) h]
    simp only [kingW1, wsK, Nat.mul_assoc]
  · rw [ite_eq_right h]; exact Nat.zero_le _

end

/-- Boards with the king on file `f`, rank `r`. -/
def totM (c : Color) (r : Nat) (f : Fin 8) (q : Fin 8 → Nat → Sh → Bool) : FP :=
  mulF (kingM r (q f)) (mulF (sideM c r f.val true q (7 - f.val)) (sideM c r f.val false q f.val))

open Classical in
theorem totM_ge (c : Color) (r : Nat) (hr : r < 8) (f : Fin 8) (q : Fin 8 → Nat → Sh → Bool)
    (φ : Stat → Nat) :
    S Cols (fun col => S (Side (7 - f.val)) fun R => S (Side f.val) fun L =>
      if okM (q f) col ∧ okMs f.val true q R ∧ okMs f.val false q L then
        kingW1 r col * (sideW c r R * sideW c r L) *
          φ ((cstat col).add ((statS R).add (statS L))) else 0) ≤ ev (totM c r f q) φ := by
  unfold totM
  rw [ev_mul]
  refine Nat.le_trans ?_ (kingM_ge r hr (q f) _)
  apply S_mono; intro col _
  by_cases h1 : okM (q f) col
  · rw [ite_eq_left h1, ev_mul]
    refine Nat.le_trans ?_ (Nat.mul_le_mul_left _ (sideM_ge c r f.val true q (7 - f.val) _))
    rw [← S_mul_left]
    apply S_mono; intro R _
    by_cases h2 : okMs f.val true q R
    · rw [ite_eq_left h2]
      refine Nat.le_trans ?_ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (sideM_ge c r f.val false q f.val _)))
      rw [← S_mul_left, ← S_mul_left]
      apply S_mono; intro L _
      by_cases h3 : okMs f.val false q L
      · rw [ite_eq_left ⟨h1, h2, h3⟩, ite_eq_left h3]; exact Nat.le_of_eq (by ac_rfl)
      · rw [ite_eq_right (fun h => h3 h.2.2)]; exact Nat.zero_le _
    · rw [S_eq_zero (fun L _ => ite_eq_right (fun h => h2 h.2.1))]; exact Nat.zero_le _
  · rw [S_eq_zero]
    · exact Nat.zero_le _
    · intro R _; exact S_eq_zero (fun L _ => ite_eq_right (fun h => h1 h.1))

/-! ## The bound -/

/-- Codes with local classes. -/
def codesL (c : Color) (f r : Fin 8) : List Code :=
  Cols.flatMap fun col => (Side (7 - f.val)).flatMap fun R => (Side f.val).flatMap fun L =>
    (pi ((posAllL r.val f.val f col R L).map (opts (G2 c)))).map fun τ => (col, R, L, τ)

theorem codeK_memL {b : Board} {c : Color} {f r : Fin 8} (h : KB b c f r) :
    codeK c b f r ∈ codesL c f r := by
  unfold codesL codeK
  rw [← tagsL]
  simp only [List.mem_flatMap, List.mem_map]
  refine ⟨_, colB_mem c b f, _, sideB_mem c b _ true _, _, sideB_mem c b _ false _, _, ?_, rfl⟩
  apply mem_pi_map
  intro p hp
  unfold posBL posAllL at hp
  rw [List.mem_append, List.mem_append] at hp
  rcases hp with hp | hp | hp
  · exact tag_king h p hp
  · exact tag_sideL h true (7 - f.val) (by simp [nSide]) p hp
  · exact tag_sideL h false f.val (by simp [nSide]) p hp

theorem posL_length (r f : Nat) (δ : Bool) (R : List (List Sh)) :
    (posL r f δ R).length = (statS R).k := by
  induction R with
  | nil => rfl
  | cons col R ih => simp only [posL, List.length_append, posAt_length, ih, statS, Stat.add]

theorem posAllL_length (r f : Nat) (g : Fin 8) (col : List Sh) (R L : List (List Sh)) :
    (posAllL r f g col R L).length = (stK col R L).k := by
  simp only [posAllL, posK, List.length_append, posAt_length, posL_length, stK, Stat.add]

theorem okMs_board {c : Color} {b : Board} {q : Fin 8 → Nat → Sh → Bool}
    (h : ∀ g, okM (q g) (colB c b g)) (f : Nat) (δ : Bool) (n : Nat) :
    okMs f δ q (sideB c b f δ n) := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨by rw [sideB_length]; exact h _, ih⟩

theorem okSide_len {c : Color} {r : Nat} {R : List (List Sh)} (h : okSide c r R) :
    ∀ col ∈ R, col.length = 8 := by
  induction R with
  | nil => simp
  | cons a R ih =>
    intro col hc
    rcases List.mem_cons.1 hc with rfl | hc
    · exact h.1
    · exact ih h.2.2 col hc

/-- Boards with an unattacked king of color `c` on a given square and prescribed contents. -/
theorem king_cardM (c : Color) (cc : Nat → Nat → Nat → Nat → Nat) (hcc : LetterBound c cc)
    (f r : Fin 8) (q : Fin 8 → Nat → Sh → Bool) :
    ∃ N, 2 ^ 40 * N ≤ endL r.val (7 - f.val) * endL r.val f.val * ev (totM c r.val f q) (cS cc) ∧
      CardLE (fun b : Board => KB b c f r ∧ ∀ g, okM (q g) (colB c b g)) N := by
  classical
  let good : List Sh → List (List Sh) → List (List Sh) → Prop := fun col R L =>
    (okM (q f) col ∧ okMs f.val true q R ∧ okMs f.val false q L) ∧
    okKing r.val col ∧ okSide c r.val R ∧ okSide c r.val L ∧ (stK col R L).x = 1
  let Q : Code → Bool := fun z =>
    decide (good z.1 z.2.1 z.2.2.1 ∧ matF (stK z.1 z.2.1 z.2.2.1).w (stK z.1 z.2.1 z.2.2.1).b
      (stK z.1 z.2.1 z.2.2.1).m 2 0 0 (Chess.Count.cnt z.2.2.2) = 1)
  refine ⟨S (codesL c f r) fun z => if Q z then 1 else 0, ?_, ?_⟩
  · refine Nat.le_trans ?_ (Nat.mul_le_mul_left _ (totM_ge c r.val r.isLt f q (cS cc)))
    unfold codesL
    simp only [S_flatMap, S_map, ← S_mul_left]
    apply S_mono; intro col _
    apply S_mono; intro R hR
    apply S_mono; intro L hL
    simp only [S_mul_left]
    have hRl : R.length = 7 - f.val := by simpa using length_of_mem_pi hR
    have hLl : L.length = f.val := by simpa using length_of_mem_pi hL
    by_cases hg : good col R L
    · obtain ⟨hgm, hg⟩ := hg
      rw [ite_eq_left hgm]
      have hrel := allL_rel c r.val f.val r.isLt f col R L hg.1 (by omega) hg.2.1 (by omega) hg.2.2.1
      simp only [hRl, hLl, isJ_split] at hrel
      rw [show (posAllL r.val f.val f col R L).countP isH =
        cH (posAllL r.val f.val f col R L) from rfl] at hrel
      have hc1 := king_counts r.val r.isLt f col hg.1.1
      have hc2 := sideL_counts r.val f.val true r.isLt R (by omega) (okSide_len hg.2.1)
      have hc3 := sideL_counts r.val f.val false r.isLt L (by omega) (okSide_len hg.2.2.1)
      have hk1 := knT_le r.val R.length r.isLt (by omega)
      have hk2 := knT_le r.val L.length r.isLt (by omega)
      have h01 : (if R.length = 0 then 0 else 1) ≤ 1 := by split <;> omega
      have h02 : (if L.length = 0 then 0 else 1) ≤ 1 := by split <;> omega
      have h03 : (if R.length = 0 then 0 else 2) ≤ 2 := by split <;> omega
      have h04 : (if L.length = 0 then 0 else 2) ≤ 2 := by split <;> omega
      have hlb := hcc (posAllL r.val f.val f col R L) (stK col R L).w (stK col R L).b
        (stK col R L).m (stK_m_le col R L).1 (stK_m_le col R L).2
        (by simp only [cO, posAllL, List.countP_append]; omega)
        (by simp only [cG, posAllL, List.countP_append]; omega)
        (by simp only [cH, posAllL, List.countP_append]; omega)
      rw [posAllL_length] at hlb
      have hA : S (pi ((posAllL r.val f.val f col R L).map (opts (G2 c)))) (fun τ =>
          if Q (col, R, L, τ) = true then 1 else 0) ≤
          asg (G2 c) (posAllL r.val f.val f col R L)
            (matF (stK col R L).w (stK col R L).b (stK col R L).m 2 0 0) := by
        apply S_mono; intro τ _
        by_cases h : Q (col, R, L, τ) = true
        · rw [ite_eq_left h]
          have := (of_decide_eq_true h).2
          exact Nat.le_of_eq this.symm
        · simp [h]
      generalize cO (posAllL r.val f.val f col R L) + cG (posAllL r.val f.val f col R L) = J at *
      generalize cH (posAllL r.val f.val f col R L) = H at *
      have hcS : cS cc (stK col R L) = cc (stK col R L).k (stK col R L).w (stK col R L).b
          (stK col R L).m := ite_eq_left hg.2.2.2
      change _ ≤ _ * (_ * cS cc (stK col R L))
      rw [hcS]
      generalize cc (stK col R L).k (stK col R L).w (stK col R L).b (stK col R L).m = C at *
      refine Nat.le_trans (Nat.mul_le_mul_left _ hA) ?_
      have hp : 0 < 4 ^ J * 8 ^ H := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
      apply Nat.le_of_mul_le_mul_right _ hp
      calc _ = 2 ^ 40 * (asg (G2 c) (posAllL r.val f.val f col R L)
            (matF (stK col R L).w (stK col R L).b (stK col R L).m 2 0 0) * (4 ^ J * 8 ^ H)) := by
              ac_rfl
        _ ≤ 2 ^ 40 * (C * (3 ^ J * 7 ^ H)) := Nat.mul_le_mul_left _ hlb
        _ = C * (3 ^ J * 7 ^ H * 2 ^ 40) := by ac_rfl
        _ = _ := by rw [← hrel]; ac_rfl
    · have : S (pi ((posAllL r.val f.val f col R L).map (opts (G2 c)))) (fun τ =>
          if Q (col, R, L, τ) = true then 1 else 0) = 0 := by
        apply S_eq_zero; intro τ _
        apply ite_eq_right
        intro h; exact hg (of_decide_eq_true h).1
      rw [this]; exact Nat.zero_le _
  · apply CardLE.of_list (codesL c f r) (fun b => codeK c b f r) Q
    · intro b b' _ _ h; exact codeK_inj h
    · intro b h
      obtain ⟨h, hm⟩ := h
      refine ⟨codeK_memL h, ?_⟩
      apply decide_eq_true
      refine ⟨⟨⟨hm f, okMs_board hm _ _ _, okMs_board hm _ _ _⟩, okKing_board h,
        okSide_board h true _ (by simp [nSide]), okSide_board h false _ (by simp [nSide]), ?_⟩, ?_⟩
      · simp only [codeK, st_x]; exact numK h.inv _
      · simp only [codeK, st_w, st_b, st_m]; exact codeK_ok c b f r h.inv

end Chess.Count
