import ChessBound.R5Total
import ChessBound.R5Quick
import ChessBound.R6Lump
/-!
# Evaluation of the compressed machine: one file

As `R5Step`, with functions of the machine in the place of pawn states. The coefficients have `sb` more bits, so every
combination is divided by `2 ^ sb` (rounded up) before the cells.
-/

namespace Chess.R6
open Count R5

/-! ## Only the values in reach of a file matter -/

theorem gN_plain (cs : List Cell) (hc : plain cs = true) (n : Nat) (hn : cs.countP pawnCell ≤ n)
    {N N' : Nat → Nat → Nat} (X X' : Nat → Nat → Nat → Nat) (hN : ∀ t ≤ n, ∀ i, N t i ≤ N' t i) (i : Nat) :
    gN cs N X i ≤ gN cs N' X' i := by
  induction cs generalizing n N N' X X' i with
  | nil => exact hN 0 (Nat.zero_le _) i
  | cons c cs ih =>
    unfold plain at hc
    rw [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hc
    rw [List.countP_cons] at hn
    simp only [gN]
    refine dOp_mono c (ih hc.2 n (by omega) _ _ hN) (fun hb => ?_) (fun hx => ?_) i
    · rw [show pawnCell c = true by simp [pawnCell, hb], ite_eq_left rfl] at hn
      exact ih hc.2 (n - 1) (by omega) _ _ fun t ht => hN (t + 1) (by omega)
    · rw [hc.1] at hx; cases hx

theorem gN_fits (cs : List Cell) (u J n : Nat) (hc : fits u cs J n = true)
    {N N' : Nat → Nat → Nat} {X X' : Nat → Nat → Nat → Nat} (hN : ∀ t ≤ n, ∀ i, N t i ≤ N' t i)
    (hX : ∀ j ≤ J, ∀ t ≤ u, ∀ i, X j t i ≤ X' j t i) (i : Nat) : gN cs N X i ≤ gN cs N' X' i := by
  induction cs generalizing J n N N' X X' i with
  | nil => exact hN 0 (Nat.zero_le _) i
  | cons c cs ih =>
    simp only [gN]
    simp only [fits] at hc
    by_cases hx : usesX c = true
    · rw [ite_eq_left hx] at hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      refine dOp_mono c (gN_plain cs hc.1.1.2 n (by omega) _ _ hN) (fun hb => ?_) (fun _ => ?_) i
      · cases c <;> simp_all [usesX, usesB]
      · exact gN_plain cs hc.1.1.2 u hc.2 _ _ fun t ht => hX 0 (Nat.zero_le _) t ht
    · rw [ite_eq_right hx] at hc
      by_cases hb : usesB c = true
      · rw [ite_eq_left hb] at hc
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
        have tl : ∀ t ≤ n - 1, ∀ i, N (t + 1) i ≤ N' (t + 1) i := fun t ht => hN _ (by omega)
        rcases hc.2 with h | h
        · exact dOp_mono c (gN_plain cs h.1 n (by omega) _ _ hN) (fun _ => gN_plain cs h.1 (n - 1) (by omega) _ _ tl)
            (fun h => (hx h).elim) i
        · have hf := fits_mono u cs (J - 1) (n - 1) h.2
          rw [show J - 1 + 1 = J by omega, show n - 1 + 1 = n by omega] at hf
          exact dOp_mono c (ih J n hf hN hX) (fun _ => ih (J - 1) (n - 1) h.2 tl fun j hj t ht => hX _ (by omega) t ht)
            (fun h => (hx h).elim) i
      · rw [ite_eq_right hb] at hc
        exact dOp_mono c (ih J n hc hN hX) (fun h => (hb h).elim) (fun h => (hx h).elim) i

theorem uF_plain_count (u : Nat) (l : List Cell) (J n : Nat) (hp : plain l = true) (hf : fits u l J n = true) :
    l.countP pawnCell ≤ n := by
  induction l generalizing J n with
  | nil => exact Nat.zero_le _
  | cons c l ih =>
    unfold plain at hp
    rw [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hp
    simp only [fits, hp.1, Bool.false_eq_true, ite_false] at hf
    rw [List.countP_cons]
    by_cases hb : usesB c = true
    · rw [ite_eq_left hb] at hf
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hf
      have : (if pawnCell c = true then 1 else 0) ≤ 1 := by split <;> omega
      rcases hf.2 with h | h
      · omega
      · have := ih _ _ hp.2 h.2; omega
    · rw [ite_eq_right hb] at hf
      have h1 : pawnCell c = false := by simp [pawnCell, hp.1, hb]
      rw [h1]; exact ih _ _ hp.2 hf

/-! ## One entry -/

/-- Data of a function: rows used, and for each type the list of the coefficients and functions behind the file. -/
abbrev BR := Nat × List (List (Nat × Nat))

def lenT (τ : Nat) : Nat := if τ < 7 then τ else if τ = 7 then 1 else 2

theorem lenT_xt {j t : Nat} (h : j + t ≤ 5) : lenT (xt j t) = j + t + 1 := by
  have : (List.range 6).all (fun j => (List.range 6).all fun t => !(Nat.ble (j + t) 5) || Nat.beq (lenT (xt j t)) (j + t + 1))
    = true := by decide
  have h1 := List.all_eq_true.1 (List.all_eq_true.1 this j (List.mem_range.2 (by omega))) t (List.mem_range.2 (by omega))
  rw [Nat.ble_eq_true_of_le h] at h1
  exact Nat.eq_of_beq_eq_true (by simpa using h1)

theorem lenT_le (τ : Nat) : lenT τ ≤ 6 := by
  unfold lenT; split
  · omega
  · split <;> omega

/-- The arguments of the function of a file. -/
def arg6 (sb : Nat) {n : Nat} (V : P Nat n) (R : BR) (τ : Nat) : Nat := rnd sb (repT R.1) (sm V (R.2.getD τ []))

def args6 (sb : Nat) (sp : Bool) (J u : Nat) {n : Nat} (V : P Nat n) (R : BR) : List Nat :=
  (List.range 7).map (arg6 sb V R) ++
    if sp then (List.range (J + 1)).flatMap fun j => (List.range (u + 1)).map fun t => arg6 sb V R (xt j t) else []

def leaf6 (sb a : Nat) (F : Cur a) (s : Nat) (sp : Bool) (J u : Nat) {n : Nat} (V : P Nat n) (R : BR) : Nat :=
  rnd s (repT R.1) (app a F (args6 sb sp J u V R))

/-- Sizes of the data of a function. -/
structure BSz {n : Nat} (sb : Nat) (V : P Nat n) (G : Nat → Nat → Nat) (R : BR) : Prop where
  r : R.1 ≤ 39
  T : ∀ τ < 10, S (R.2.getD τ []) (fun y => y.1) ≤ 2 ^ (lenT τ + sb) ∧
    ∀ y ∈ R.2.getD τ [], ∃ r' ≤ R.1, Bd r' (V.get y.2) (G y.2) (2 ^ Pb)

theorem arg6_ok {n sb : Nat} (hsb : sb ≤ 40) {V : P Nat n} {G : Nat → Nat → Nat} {R : BR} (h : BSz sb V G R) {τ : Nat}
    (hτ : τ < 10) : ∃ g, Bd R.1 (arg6 sb V R τ) g (2 ^ lenT τ * 2 ^ Pb) ∧ ∀ i, smG G (R.2.getD τ []) i ≤ 2 ^ sb * g i := by
  have hl := lenT_le τ
  have hW : (2 : Nat) ^ W = 2 ^ 6 * 2 ^ 40 * 2 ^ Pb * 2 ^ 16 := by
    rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]; congr 1; unfold W Pb; rfl
  have h1 : (2 : Nat) ^ (lenT τ + sb) = 2 ^ lenT τ * 2 ^ sb := Nat.pow_add _ _ _
  have h2 : (2 : Nat) ^ lenT τ ≤ 2 ^ 6 := Nat.pow_le_pow_right (by decide) hl
  have h3 : (2 : Nat) ^ sb ≤ 2 ^ 40 := Nat.pow_le_pow_right (by decide) hsb
  have h4 : 2 ^ (lenT τ + sb) * 2 ^ Pb ≤ 2 ^ 6 * 2 ^ 40 * 2 ^ Pb := by
    rw [h1]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul h2 h3)
  have h5 : 1 ≤ 2 ^ Pb := Nat.two_pow_pos _
  have h6 : (2 : Nat) ^ 40 ≤ 2 ^ 6 * 2 ^ 40 * 2 ^ Pb := by omega
  have hb := sm_bd h.r V G _ (h.T τ hτ).2 (h.T τ hτ).1 (by omega)
  obtain ⟨g, h7, h8⟩ := rnd_bd (s := sb) (p := 2 ^ lenT τ * 2 ^ Pb) (by unfold W; omega) hb (by omega) (by
    rw [Nat.mul_add, Nat.mul_one, h1]
    refine Nat.le_of_eq ?_
    congr 1; ac_rfl)
  exact ⟨g, by unfold arg6; rw [repT_eq _ h.r]; exact h7, h8⟩

theorem getD_map_range {α : Type} (n : Nat) (f : Nat → α) (t : Nat) (a : α) :
    ((List.range n).map f).getD t a = if t < n then f t else a := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : t < n
  · rw [List.getElem?_range h, ite_eq_left h]; rfl
  · rw [List.getElem?_eq_none (by simpa using h), ite_eq_right h]; rfl

theorem args6_len (sb : Nat) (sp : Bool) (J u : Nat) {n : Nat} (V : P Nat n) (R : BR) :
    (args6 sb sp J u V R).length = 7 + if sp then (J + 1) * (u + 1) else 0 := by
  have hsum : ∀ (l : List Nat) (c : Nat), (l.map fun _ => c).sum = l.length * c := by
    intro l c
    induction l with
    | nil => simp
    | cons _ l ih => rw [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.succ_mul, Nat.add_comm]
  unfold args6
  cases sp <;> simp [List.length_flatMap, hsum]

/-- One entry of the vector before the file. -/
theorem leaf6_ok {M : Nat → Nat} (hM : MaskOK M) {sp kg : Bool} {cs : List Cell} {J u a s sb : Nat} {F : Cur a}
    (hF : AllEq a F (genL M sp kg cs J u)) (ha : a = 7 + if sp then (J + 1) * (u + 1) else 0) (hJ : J + u ≤ 5)
    (hc : fileOK kg cs J u = true) (hsp : sp = false → plain cs = true) (hs : fileGr kg cs + 1 ≤ 2 ^ s) (hs' : s ≤ 60)
    (hsb : sb ≤ 40) {n : Nat} {V : P Nat n} {G : Nat → Nat → Nat} {R : BR} (hz : BSz sb V G R) :
    ∃ g, Bd R.1 (leaf6 sb a F s sp J u V R) g (2 ^ Pb) ∧
      ∀ i, ET (kg, cs) (fun τ => smG G (R.2.getD τ [])) i ≤ 2 ^ (sb + s) * g i := by
  -- the arguments
  have hA : ∃ A : Nat → Nat → Nat, ∀ τ < 10, Bd R.1 (arg6 sb V R τ) (A τ) (2 ^ lenT τ * 2 ^ Pb) ∧
      ∀ i, smG G (R.2.getD τ []) i ≤ 2 ^ sb * A τ i := by
    classical
    refine ⟨fun τ => if h : τ < 10 then (arg6_ok hsb hz h).choose else fun _ => 0, fun τ h => ?_⟩
    simp only [h, dite_true]
    exact (arg6_ok hsb hz h).choose_spec
  obtain ⟨A, hA⟩ := hA
  have hE : ∀ i, ET (kg, cs) (fun τ => smG G (R.2.getD τ [])) i ≤ 2 ^ sb * ET (kg, cs) A i := by
    intro i
    rw [← ET_smul]
    exact ET_mono _ (fun τ hτ j => (hA τ (by rcases hτ with h | h <;> omega)).2 j) i
  -- the packed evaluation
  let N : List Nat := (List.range 7).map (arg6 sb V R)
  let X : List (List Nat) := if sp then (List.range (J + 1)).map fun j => (List.range (u + 1)).map fun t =>
    arg6 sb V R (xt j t) else []
  have hg : app a F (args6 sb sp J u V R) = genF M kg cs N X := by
    rw [hF.app _ (by rw [args6_len, ha])]
    unfold genL
    congr 1
    show _ = if sp then _ else _
    cases sp with
    | false => rfl
    | true =>
      simp only [ite_true]
      apply List.map_congr_left; intro j hj
      apply List.map_congr_left; intro t ht
      have hj := List.mem_range.1 hj
      have ht := List.mem_range.1 ht
      unfold args6
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
      simp only [List.length_map, List.length_range, Nat.add_sub_cancel_left, ite_true]
      rw [← List.getD_eq_getElem?_getD]
      exact flat_getD (fun j t => arg6 sb V R (xt j t)) (J + 1) (u + 1) j t hj ht
  have hN : RowB R.1 N ((List.range 7).map A) (2 ^ Pb) := by
    intro t
    show Bd _ (((List.range 7).map _).getD t 0) _ _
    rw [getD_map_range, getD_map_range]
    by_cases ht : t < 7
    · rw [ite_eq_left ht, ite_eq_left ht]
      have := (hA t (by omega)).1
      rwa [show lenT t = t by unfold lenT; exact ite_eq_left ht] at this
    · rw [ite_eq_right ht, ite_eq_right ht]; exact Bd.zero hz.r _
  have hW : (2 : Nat) ^ W = 2 ^ 60 * 2 ^ Pb * 4 := by
    rw [show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_add, ← Nat.pow_add]; congr 1; unfold W Pb; rfl
  have hs60 : (2 : Nat) ^ s ≤ 2 ^ 60 := Nat.pow_le_pow_right (by decide) hs'
  have hP : 1 ≤ 2 ^ Pb := Nat.two_pow_pos _
  have h60 : 2 ^ 60 ≤ 2 ^ 60 * 2 ^ Pb := Nat.le_mul_of_pos_right _ hP
  have hg0 : ∀ g, g + 1 ≤ 2 ^ s → g * 2 ^ Pb + 2 ^ s ≤ 2 ^ W ∧ g * 2 ^ Pb + 2 ^ s ≤ 2 ^ s * (2 ^ Pb + 1) ∧
      g * 2 ^ Pb < 2 ^ W := by
    intro g hg
    have h1 : g * 2 ^ Pb ≤ 2 ^ s * 2 ^ Pb := Nat.mul_le_mul_right _ (by omega)
    have h2 : 2 ^ s * 2 ^ Pb ≤ 2 ^ 60 * 2 ^ Pb := Nat.mul_le_mul_right _ hs60
    have h3 := Nat.two_pow_pos s
    refine ⟨by omega, ?_, by omega⟩
    rw [Nat.mul_add, Nat.mul_one]; omega
  have hc0 := hc
  simp only [fileOK, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hc
  obtain ⟨⟨hc1, hc2⟩, hc3⟩ := hc
  have hc1 : ∀ c ∈ cs, c.ok = true := fun c h => List.all_eq_true.1 hc1 c h
  -- it is enough to bound the value before the last rounding
  have fin : ∀ x f c, Bd R.1 x f (c * 2 ^ Pb) → c + 1 ≤ 2 ^ s → genF M kg cs N X = x →
      (∀ i, ET (kg, cs) A i ≤ f i) → ∃ g, Bd R.1 (leaf6 sb a F s sp J u V R) g (2 ^ Pb) ∧
      ∀ i, ET (kg, cs) (fun τ => smG G (R.2.getD τ [])) i ≤ 2 ^ (sb + s) * g i := by
    intro x f c h1 h2 h3 h4
    have h5 := hg0 c h2
    obtain ⟨g, h6, h7⟩ := rnd_bd (s := s) (p := 2 ^ Pb) (by unfold W; omega) h1 h5.1 h5.2.1
    refine ⟨g, by unfold leaf6; rw [hg, h3, repT_eq R.1 hz.r]; exact h6, fun i => ?_⟩
    refine Nat.le_trans (hE i) ?_
    rw [Nat.pow_add, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.le_trans (h4 i) (h7 i))
  have hAF : ∀ t i, (((List.range 7).map A).getD t fun _ => 0) i = if t < 7 then A t i else 0 := fun t i => range_getF A i
  cases kg with
  | false =>
    have hs : grs cs + 1 ≤ 2 ^ s := by simpa [fileGr] using hs
    let Y : List (List (Nat → Nat)) := if sp then (List.range (J + 1)).map fun j => (List.range (u + 1)).map fun t =>
      A (xt j t) else []
    have hX : ∀ j, RowB R.1 (X.getD j []) (Y.getD j []) (2 ^ j * (2 * 2 ^ Pb)) := by
      intro j t
      cases sp with
      | false => simpa [X, Y] using Bd.zero hz.r _
      | true =>
        show Bd _ (((if true = true then _ else _ : List (List Nat)).getD j []).getD t 0)
          (((if true = true then _ else _ : List (List (Nat → Nat))).getD j []).getD t fun _ => 0) _
        rw [ite_eq_left rfl, ite_eq_left rfl, getD_map_range, getD_map_range]
        by_cases hj : j < J + 1
        · rw [ite_eq_left hj, ite_eq_left hj, getD_map_range, getD_map_range]
          by_cases ht : t < u + 1
          · rw [ite_eq_left ht, ite_eq_left ht]
            have h5 : j + t ≤ 5 := by omega
            have := (hA _ (xt_lt h5)).1
            rw [lenT_xt h5] at this
            refine this.mono (Nat.le_of_eq ?_)
            rw [Nat.pow_succ, Nat.pow_add]; ac_rfl
          · rw [ite_eq_right ht, ite_eq_right ht]; exact Bd.zero hz.r _
        · rw [ite_eq_right hj, ite_eq_right hj]; simpa using Bd.zero hz.r _
    refine fin _ _ (grs cs) (uF_bd hM hz.r cs hc1 N X _ Y _ hN hX (hg0 _ hs).2.2) hs rfl fun i => ?_
    rw [gF_eq]
    simp only [ET, Bool.false_eq_true, ite_false]
    cases hp : plain cs with
    | true =>
      have hn : cs.countP pawnCell ≤ 6 := by
        have := uF_plain_count u cs J 6 hp hc2
        exact this
      exact gN_plain cs hp 6 hn _ _ (fun t _ i => Nat.le_of_eq (hAF t i).symm) i
    | false =>
      have hsp : sp = true := by
        cases sp with
        | true => rfl
        | false => rw [hsp rfl] at hp; cases hp
      refine gN_fits cs u J 6 hc2 (fun t _ i => Nat.le_of_eq (hAF t i).symm) (fun j hj t ht i => ?_) i
      show _ ≤ (((if sp = true then _ else _ : List (List (Nat → Nat))).getD j []).getD t fun _ => 0) i
      rw [ite_eq_left hsp, getD_map_range, ite_eq_left (show j < J + 1 by omega), getD_map_range,
        ite_eq_left (show t < u + 1 by omega), ite_eq_left ⟨rfl, by omega⟩]
      exact Nat.le_refl _
  | true =>
    have hpl : plain cs = true := by simpa using hc3
    have hs : 2 * grs cs + 1 ≤ 2 ^ s := by simpa [fileGr] using hs
    have pIn0 : pIn M 0 = 0 := by
      unfold pIn
      show ((0 >>> _) &&& _) * _ = 0
      rw [Nat.zero_shiftRight, Nat.zero_and, Nat.zero_mul]
    have dIn0 : dIn (fun _ => 0) = fun _ => 0 := by funext i; simp [dIn]
    have hNb' : RowB R.1 (N.map (pIn M)) (((List.range 7).map A).map dIn) (2 ^ Pb) := by
      intro t
      rw [map_getD _ _ _ 0 _ pIn0, map_getD _ _ _ (fun _ => 0) _ dIn0]
      exact pIn_bd hM (hN t)
    have h5 := (hg0 _ hs).2.2
    have e2 : 2 * grs cs * 2 ^ Pb = grs cs * 2 ^ Pb + grs cs * 2 ^ Pb := by rw [Nat.mul_assoc, Nat.two_mul]
    have h1 := pOut_bd hM (uF_bd hM hz.r cs hc1 _ [] _ [] _ hNb' (fun j t => by
      simpa using Bd.zero hz.r _) (by omega)) (by omega)
    rw [← e2] at h1
    refine fin _ _ _ h1 hs rfl fun i => ?_
    simp only [ET, ite_true]
    refine dOut_mono (fun j => ?_) i
    rw [gF_eq]
    refine gN_plain cs hpl 6 (uF_plain_count u cs J 6 hpl hc2) _ _ (fun t ht k => ?_) j
    rw [map_getD _ _ _ (fun _ => 0) _ dIn0]
    refine dIn_mono (fun m => ?_) k
    rw [hAF]; exact Nat.le_refl _

/-! ## Vectors -/

/-- The first `m` entries of `V` bound the functions `H t`, up to the factor `e`; `rr` gives the rows used. -/
def VecF {n : Nat} (m : Nat) (rr V : P Nat n) (H : Nat → Nat → Nat) (e : Nat) : Prop :=
  ∃ G : Nat → Nat → Nat, (∀ t < m, Bd (rr.get t) (V.get t) (G t) (2 ^ Pb)) ∧ ∀ t < m, ∀ i, H t i ≤ e * G t i

/-- Sizes in the data of a function: `rr` rows used by the functions behind the file, `m'` their number. -/
def szB {n' : Nat} (sb m' : Nat) (rr' : P Nat n') (r : Nat) (R : BR) : Bool :=
  Nat.beq R.1 r && Nat.ble r 39 && (List.range 10).all fun τ =>
    Nat.ble (S (R.2.getD τ []) fun y => y.1) (2 ^ (lenT τ + sb)) &&
      (R.2.getD τ []).all fun z => Nat.blt z.2 m' && Nat.ble (rr'.get z.2) r

theorem VecF.step {n n' : Nat} {sb k m m' : Nat} {rows : P BR n} {rr : P Nat n} {rr' : P Nat n'}
    {B : Mch} {top : Nat → Nat → Nat} {fl : Nat → Bool × List Cell}
    (hB : ∀ t < m, B (7 - k) t = fun τ => (rows.get t).2.getD τ [])
    (hR : ∀ t < m, szB sb m' rr' (rr.get t) (rows.get t) = true)
    {V : P Nat n'} {e : Nat} (hV : VecF m' rr' V (HC B top fl k) e) {M : Nat → Nat} (hM : MaskOK M) {kg sp : Bool}
    {cs : List Cell} (hf : fl (7 - k) = (kg, cs)) {J u s a : Nat} {F : Cur a} (hF : AllEq a F (genL M sp kg cs J u))
    (hsb : sb ≤ 40) (hc : (Nat.beq a (7 + if sp then (J + 1) * (u + 1) else 0) && (sp || plain cs) &&
      Nat.ble (J + u) 5 && fileOK kg cs J u && Nat.ble (fileGr kg cs + 1) (2 ^ s) && Nat.ble s 60) = true) :
    VecF m rr (rows.map (leaf6 sb a F s sp J u V)) (HC B top fl (k + 1)) (e * 2 ^ (sb + s)) := by
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hc
  obtain ⟨G, hG1, hG2⟩ := hV
  have key : ∀ t < m, ∃ g, Bd (rr.get t) ((rows.map (leaf6 sb a F s sp J u V)).get t) g (2 ^ Pb) ∧
      ∀ i, HC B top fl (k + 1) t i ≤ e * 2 ^ (sb + s) * g i := by
    intro t ht
    have hz := hR t ht
    simp only [szB, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hz
    obtain ⟨⟨z1, z2⟩, z3⟩ := hz
    have z1 := Nat.eq_of_beq_eq_true z1
    have z2 := Nat.le_of_ble_eq_true z2
    have hb : BSz sb V G (rows.get t) := by
      refine ⟨by rw [z1]; exact z2, fun τ hτ => ⟨Nat.le_of_ble_eq_true (z3 τ hτ).1, fun y hy => ?_⟩⟩
      have h7 := (z3 τ hτ).2 y hy
      exact ⟨rr'.get y.2, by rw [z1]; exact Nat.le_of_ble_eq_true h7.2, hG1 _ (Nat.le_of_ble_eq_true h7.1)⟩
    obtain ⟨g, g1, g2⟩ := leaf6_ok hM hF (Nat.eq_of_beq_eq_true h1) (Nat.le_of_ble_eq_true h3) h4
      (fun h => by rw [h] at h2; simpa using h2) (Nat.le_of_ble_eq_true h5) (Nat.le_of_ble_eq_true h6) hsb hb
    refine ⟨g, by rw [P.get_map, ← z1]; exact g1, fun i => ?_⟩
    simp only [HC]
    rw [hf, hB t ht, Nat.mul_assoc]
    refine Nat.le_trans ?_ (Nat.mul_le_mul_left e (g2 i))
    rw [← ET_smul]
    refine ET_mono _ (fun τ hτ j => ?_) i
    unfold smG
    rw [← S_mul_left]
    refine S_mono fun y hy => ?_
    have h7 := (z3 τ (by rcases hτ with h | h <;> omega)).2 y hy
    calc y.1 * HC B top fl k y.2 j ≤ y.1 * (e * G y.2 j) :=
          Nat.mul_le_mul_left _ (hG2 _ (Nat.le_of_ble_eq_true h7.1) j)
      _ = e * (y.1 * G y.2 j) := by ac_rfl
  classical
  refine ⟨fun t => if h : t < m then (key t h).choose else fun _ => 0, fun t ht => ?_, fun t ht i => ?_⟩
  · simp only [ht, dite_true]; exact (key t ht).choose_spec.1
  · simp only [ht, dite_true]; exact (key t ht).choose_spec.2 i

/-- A table of the machine in fast form: `St F s V` is the vector before file `d`. -/
def StepF {n n' : Nat} (B : Mch) (sb d a : Nat) (sp : Bool) (J u m m' : Nat) (rr : P Nat n) (rr' : P Nat n')
    (St : Cur a → Nat → P Nat n' → P Nat n) : Prop :=
  ∀ (k : Nat) (top : Nat → Nat → Nat) (fl : Nat → Bool × List Cell) (V : P Nat n') (e : Nat) (M : Nat → Nat)
    (kg : Bool) (cs : List Cell) (F : Cur a) (s : Nat), d = 7 - k →
    VecF m' rr' V (HC B top fl k) e → MaskOK M → fl d = (kg, cs) → AllEq a F (genL M sp kg cs J u) →
    (Nat.beq a (7 + if sp then (J + 1) * (u + 1) else 0) && (sp || plain cs) && Nat.ble (J + u) 5 &&
      fileOK kg cs J u && Nat.ble (fileGr kg cs + 1) (2 ^ s) && Nat.ble s 60) = true →
    VecF m rr (St F s V) (HC B top fl (k + 1)) (e * 2 ^ (sb + s))

theorem StepF.of {n n' : Nat} {B : Mch} {sb d a : Nat} {sp : Bool} {J u m m' : Nat} {rr : P Nat n} {rr' : P Nat n'}
    {St : Cur a → Nat → P Nat n' → P Nat n} {rows : P BR n} (hsb : Nat.ble sb 40 = true)
    (hB : ∀ t, B d t = fun τ => (rows.get t).2.getD τ [])
    (hR : ∀ t < m, szB sb m' rr' (rr.get t) (rows.get t) = true)
    (hS : ∀ F s V, St F s V = rows.map (leaf6 sb a F s sp J u V)) : StepF B sb d a sp J u m m' rr rr' St := by
  intro k top fl V e M kg cs F s hd hV hM hf hF hc
  subst hd
  rw [hS]
  exact VecF.step (fun t _ => hB t) hR hV hM hf hF (Nat.le_of_ble_eq_true hsb) hc

theorem HC_congr (B : Mch) (top : Nat → Nat → Nat) (fl fl' : Nat → Bool × List Cell) (k : Nat)
    (h : ∀ d < k, fl (7 - d) = fl' (7 - d)) : HC B top fl k = HC B top fl' k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext t i
    simp only [HC]
    rw [h k (by omega), ih fun d hd => h d (by omega)]

theorem VecF.congr {n : Nat} {B : Mch} {top : Nat → Nat → Nat} {m : Nat} {rr V : P Nat n}
    {fl fl' : Nat → Bool × List Cell} {k e : Nat} (h : VecF m rr V (HC B top fl k) e)
    (hf : ((List.range k).all fun d => decide (fl (7 - d) = fl' (7 - d))) = true) :
    VecF m rr V (HC B top fl' k) e := by
  rwa [← HC_congr B top fl fl' k fun d hd => of_decide_eq_true (List.all_eq_true.1 hf d (List.mem_range.2 hd))]

theorem VecF.eq {n m : Nat} {rr V V' : P Nat n} {H : Nat → Nat → Nat} {e e' : Nat} (h : VecF m rr V H e)
    (hv : V = V') (he : Nat.beq e e' = true) : VecF m rr V' H e' := by
  rw [← hv, ← Nat.eq_of_beq_eq_true he]; exact h

theorem VecF.fin {m : Nat} {rr V : P Nat 0} {H : Nat → Nat → Nat} {e v : Nat} (h : VecF m rr V H e) (hm : Nat.blt 0 m = true)
    (hv : Nat.beq (dsum V) v = true) : S (List.range 8) (fun i => H 0 i) ≤ e * v := by
  obtain ⟨G, h1, h2⟩ := h
  have hm : 0 < m := Nat.le_of_ble_eq_true hm
  rw [← Nat.eq_of_beq_eq_true hv]
  unfold dsum
  rw [← S_mul_left]
  apply S_mono; intro i _
  have := (h1 0 hm).dg i
  rw [show dig W V i = G 0 i from this]
  exact h2 0 hm i

/-! ## Forms that the kernel unfolds quickly -/

theorem map6_Q {sb a : Nat} {F : Cur a} {s : Nat} {sp : Bool} {J u n k : Nat} {V : P Nat n} {R : P BR k} {x : P Nat k}
    {f : BR → Nat} (hf : ∀ R, f R = leaf6 sb a F s sp J u V R) (h : x = P.map f R) :
    x = P.map (leaf6 sb a F s sp J u V) R := by
  rw [h, show f = leaf6 sb a F s sp J u V from funext hf]

noncomputable section

/-- `arg6` with direct recursors. -/
def arg6Q (sb n : Nat) (V : P Nat n) (R : BR) (τ : Nat) : Nat := rnd sb (repT R.1) (smQ n V (ntQ _ R.2 τ))

def args6Q (sb : Nat) (sp : Bool) (J u n : Nat) (V : P Nat n) (R : BR) : List Nat :=
  arg6Q sb n V R 0 :: arg6Q sb n V R 1 :: arg6Q sb n V R 2 :: arg6Q sb n V R 3 :: arg6Q sb n V R 4 :: arg6Q sb n V R 5 ::
  arg6Q sb n V R 6 ::
    if sp then (List.range (J + 1)).flatMap fun j => (List.range (u + 1)).map fun t => arg6Q sb n V R (xt j t) else []

def leaf6Q (sb a : Nat) (F : Cur a) (s : Nat) (sp : Bool) (J u n : Nat) (V : P Nat n) (R : BR) : Nat :=
  rnd s (repT R.1) (app a F (args6Q sb sp J u n V R))

theorem leaf6Q_eq (sb a : Nat) (F : Cur a) (s : Nat) (sp : Bool) (J u n : Nat) (V : P Nat n) (R : BR) :
    leaf6Q sb a F s sp J u n V R = leaf6 sb a F s sp J u V R := by
  have h : ∀ τ, arg6Q sb n V R τ = arg6 sb V R τ := fun τ => by unfold arg6Q arg6; rw [ntQ_eq, smQ_eq]
  unfold leaf6Q leaf6 args6Q args6
  simp only [h]
  rfl

end

end Chess.R6
