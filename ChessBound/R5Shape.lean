import ChessBound.R5Lines
/-!
# The part of one shape in the value function
-/

namespace Chess.R5
open Count

section
variable (u : Nat → Nat → Sh) (F R df dr : Nat)

/-- State of the lines between file `f - 1` and file `f`. -/
def bord (f t : Nat) : Bool := if f ≤ F then opn u F R false t (F - f) else opn u F R true t (f - F - 1)

/-- Officers on the first `f` files. -/
def offs (f : Nat) : Nat := S (List.range f) fun g => S (List.range 8) fun r => mm (u g r)

/-- Digit between file `f - 1` and file `f`. -/
def Bix (f : Nat) : Nat := 8 * offs u f + enc (bord u F R f)

def colOf (f : Nat) : List Sh := (List.range 8).map (u f)

/-- Weight of a file. -/
def gF' (f : Nat) : Nat := ((List.range 8).map (gw u F R df dr f)).prod

variable {u F R df dr}

theorem file_pth (h : Shp u F R df dr) {f : Nat} (hf : f < 8) (k r : Nat) (hr : r + k = 8) (n : Nat) :
    Pth ((List.range' r k).map (cellAt F R df dr f)) ((List.range' r k).map (u f))
      (8 * n + enc (bet u F R f r)) (8 * (n + S (List.range' r k) fun r => mm (u f r)) + enc (bet u F R f 8))
      ((List.range' r k).map (gw u F R df dr f)).prod := by
  induction k generalizing r n with
  | zero => obtain rfl : r = 8 := by omega
            exact Pth.nil _
  | succ k ih =>
    simp only [List.range'_succ, List.map_cons, List.prod_cons, S_cons]
    refine Pth.cons (cell_trans h n hf (by omega)) ?_
    have := ih (r + 1) (by omega) (n + mm (u f r))
    rwa [Nat.add_assoc] at this

theorem opn_none {δ : Bool} {t i : Nat} (h : rk R t (i + 1) = none) :
    opn u F R δ t (i + 1) = opn u F R δ t i := by
  simp only [opn, h, Bool.and_true]

theorem rk_lt (hR : R < 8) {t i y : Nat} (ht : t < 3) (h : rk R t i = some y) : y < 8 := by
  match t, ht with
  | 0, _ => simp only [rk] at h; split at h <;> cases h; omega
  | 1, _ => simp only [rk] at h; cases h; exact hR
  | 2, _ => simp only [rk] at h; split at h <;> cases h; omega

theorem bet_zero (hf : f ≠ F) {t : Nat} : bet u F R f 0 t = bord u F R f t := by
  unfold bord
  by_cases h1 : F < f
  · rw [bet_r u F R h1, ite_eq_right (by omega : ¬ f ≤ F)]
    unfold passed
    obtain ⟨i, hi⟩ : ∃ i, f - F = i + 1 := ⟨f - F - 1, by omega⟩
    rw [hi]
    cases hk : rk R t (i + 1) with
    | none => simp only [ite_true, Nat.add_sub_cancel]; exact opn_none hk
    | some y => simp
  · have h1 : f < F := by omega
    rw [bet_l u F R h1, ite_eq_left (by omega : f ≤ F)]
    unfold passed
    obtain ⟨i, hi⟩ : ∃ i, F - f = i + 1 := ⟨F - f - 1, by omega⟩
    rw [hi]
    cases hk : rk R t (i + 1) with
    | none => simp only [ite_true, Nat.add_sub_cancel]; exact (opn_none hk).symm
    | some y => simp

theorem bet_eight (hR : R < 8) (hf : f ≠ F) {t : Nat} (ht : t < 3) :
    bet u F R f 8 t = bord u F R (f + 1) t := by
  unfold bord
  by_cases h1 : F < f
  · rw [bet_r u F R h1, ite_eq_right (by omega : ¬ f + 1 ≤ F), show f + 1 - F - 1 = f - F by omega]
    unfold passed
    cases hk : rk R t (f - F) with
    | none => simp
    | some y => simp [rk_lt hR ht hk]
  · have h1 : f < F := by omega
    rw [bet_l u F R h1, ite_eq_left (by omega : f + 1 ≤ F), show F - (f + 1) = F - f - 1 by omega]
    unfold passed
    cases hk : rk R t (F - f) with
    | none => simp
    | some y => simp [rk_lt hR ht hk]

theorem offs_succ (f : Nat) : offs u (f + 1) = offs u f + S (List.range 8) fun r => mm (u f r) := by
  unfold offs; rw [S_range_succ]

theorem file_fpth (h : Shp u F R df dr) {f : Nat} (hf : f < 8) :
    FPth (fileAt F R df dr f).1 (fileAt F R df dr f).2 (colOf u f) (Bix u F R f) (Bix u F R (f + 1))
      (gF' u F R df dr f) := by
  have h1 := file_pth h hf 8 0 rfl (offs u f)
  rw [← List.range_eq_range'] at h1
  rw [← offs_succ] at h1
  unfold FPth
  by_cases hF : f = F
  · subst hF
    simp only [fileAt, decide_true, ite_true]
    have b7 : ∀ δ, enc (fun t => opn u f R δ t 0) = 7 := fun δ => rfl
    have e0 : Bix u f R f = 8 * offs u f + 7 := by
      unfold Bix
      rw [show bord u f R f = fun t => opn u f R false t 0 by
        funext t; simp only [bord, Nat.le_refl, ite_true, Nat.sub_self], b7]
    have e1 : Bix u f R (f + 1) = 8 * offs u (f + 1) + 7 := by
      unfold Bix
      rw [show bord u f R (f + 1) = fun t => opn u f R true t 0 by
        funext t; simp only [bord]; rw [ite_eq_right (by omega), show f + 1 - f - 1 = 0 by omega], b7]
    have small : ∀ r, enc (bet u f R f r) < 2 := by
      intro r
      unfold enc
      simp only [bet, ite_true, show ((1 : Nat) = 0) = False by simp, show ((2 : Nat) = 0) = False by simp, ite_false]
      cases (if r ≤ R then vert u f r R else vert u f (R + 1) r) <;> decide
    refine ⟨enc (bet u f R f 0), small 0, by omega, 8 * offs u (f + 1) + enc (bet u f R f 8), ?_, ?_, ?_⟩
    · have := small 8; omega
    · have := small 8; omega
    · rw [e0, show 8 * offs u f + 7 - 7 + enc (bet u f R f 0) = 8 * offs u f + enc (bet u f R f 0) by omega]
      exact h1
  · simp only [fileAt, decide_eq_false hF, Bool.false_eq_true, ite_false]
    unfold Bix
    rw [← enc_congr (fun t _ => bet_zero (u := u) (R := R) hF), ← enc_congr (fun t ht => bet_eight (u := u) h.hR hF ht)]
    exact h1

variable (u) in
/-- Pawn state after the first `f` files. -/
def pst : Nat → PS
  | 0 => ⟨0, 0, 0, 0⟩
  | f + 1 => act f (pst f) (wd (colOf u f))

variable (u) in
def cols : List (List Sh) := (List.range 8).map (colOf u)

variable (u F R df dr) in
/-- Weight of a shape. -/
def gA : Nat := ((List.range 8).map (gF' u F R df dr)).prod

theorem prod_reverse8 (g : Nat → Nat) :
    ((List.range 8).map fun j => g (7 - j)).prod = ((List.range 8).map g).prod := by
  show g 7 * (g 6 * (g 5 * (g 4 * (g 3 * (g 2 * (g 1 * (g 0 * 1))))))) =
    g 0 * (g 1 * (g 2 * (g 3 * (g 4 * (g 5 * (g 6 * (g 7 * 1)))))))
  ac_rfl

theorem shape_le (h : Shp u F R df dr) (H : PS → Nat → Nat) :
    gA u F R df dr * H (pst u 8) (Bix u F R 8) ≤
      bp H (fileAt F R df dr) 8 (cols u) ⟨0, 0, 0, 0⟩ (enc (bord u F R 0)) := by
  have := bp_ge H (fileAt F R df dr) (colOf u) (Bix u F R) (gF' u F R df dr) (pst u) (fun d _ => rfl)
    (fun d hd => file_fpth h hd) 8 (Nat.le_refl _)
  rw [prod_reverse8] at this
  have e : Bix u F R (8 - 8) = enc (bord u F R 0) := by simp [Bix, offs]
  rw [e] at this
  exact this

end

theorem colOf_mem (u : Nat → Nat → Sh) (f : Nat) : colOf u f ∈ Cols := by
  unfold colOf Cols
  have : List.replicate 8 allSh = (List.range 8).map fun _ => allSh := rfl
  rw [this]
  exact mem_pi_map _ (fun _ => allSh) _ fun _ _ => mem_allSh _

theorem cols_mem (u : Nat → Nat → Sh) : cols u ∈ pi (List.replicate 8 Cols) := by
  unfold cols
  have : List.replicate 8 Cols = (List.range 8).map fun _ => Cols := rfl
  rw [this]
  exact mem_pi_map _ (fun _ => Cols) _ fun f _ => colOf_mem u f

/-- The shape written as a list of columns. -/
def ofCols (l : List (List Sh)) (f r : Nat) : Sh := (l.getD f []).getD r .e

theorem fileAt_len (F R df dr d : Nat) : (fileAt F R df dr d).2.length = 8 := by simp [fileAt]

/-- The weighted sum over any selection of shapes is at most the value function. -/
theorem shapes_le (F R df dr : Nat) (H : PS → Nat → Nat) (Q : List (List Sh) → Bool) (g : List (List Sh) → Nat)
    (h : ∀ l ∈ pi (List.replicate 8 Cols), Q l = true → ∃ u : Nat → Nat → Sh, cols u = l ∧ Shp u F R df dr ∧
      g l ≤ gA u F R df dr * H (pst u 8) (Bix u F R 8)) :
    S (pi (List.replicate 8 Cols)) (fun l => if Q l then g l else 0) ≤
      S (List.range 8) fun s => VF H (fileAt F R df dr) 8 ⟨0, 0, 0, 0⟩ s := by
  rw [show (fun s => VF H (fileAt F R df dr) 8 ⟨0, 0, 0, 0⟩ s) = fun s => S (pi (List.replicate 8 Cols)) fun l =>
    bp H (fileAt F R df dr) 8 l ⟨0, 0, 0, 0⟩ s from funext fun s => VF_eq H _ (fileAt_len F R df dr) 8 _ s]
  rw [S_comm]
  apply S_mono
  intro l hl
  split
  · rename_i hq
    obtain ⟨u, rfl, h1, h2⟩ := h l hl hq
    refine Nat.le_trans (Nat.le_trans h2 (shape_le h1 H)) ?_
    exact S_le_of_mem (List.mem_range.2 (enc_lt _)) fun s => bp H (fileAt F R df dr) 8 (cols u) ⟨0, 0, 0, 0⟩ s
  · exact Nat.zero_le _

end Chess.R5
