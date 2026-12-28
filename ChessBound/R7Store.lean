import ChessBound.R7Pair
import ChessBound.R6Cert
/-!
# Stored vectors, rounded up and packed

A stored entry is an upper bound of the computed one, digit by digit: `ge8`. So the digits can be rounded up to about 22 significant bits. The stored
expression puts an entry together from four blocks of seven rows, `st rest C k`: the digits of a block stand between bits `o` and `o + w` of the digits of `C`,
which is shared by several blocks, and are shifted by `s`; `k = o + 256 w + 65536 s`. Nothing has to be proved about `st`: only values are compared.
-/

namespace Chess.R7
open Count R5 R6

noncomputable def rep56 : Nat := (2 ^ 11200 - 1) / (2 ^ 200 - 1)
noncomputable def st (rest C k : Nat) : Nat :=
  Nat.add (Nat.shiftLeft rest 11200) (Nat.shiftLeft (Nat.land (Nat.shiftRight C (Nat.mod k 256))
    (Nat.mul rep56 (Nat.sub (Nat.pow 2 (Nat.mod (Nat.div k 256) 256)) 1))) (Nat.div k 65536))

/-- `2 ^ 199` in all digits, and digits `2 ^ 129 - 1`. -/
noncomputable def gHi : Nat := Nat.mul rp7 (2 ^ 199)
noncomputable def gLo : Nat := Nat.mul rp7 (2 ^ 129 - 1)

/-- `b` has digits below `2 ^ 129`, none smaller than the one of `a`. -/
noncomputable def geE (a b : Nat) : Bool := match Nat.beq b 0 with
  | true => Nat.beq a 0
  | false => match Nat.beq (Nat.land b gLo) b with
    | true => Nat.beq (Nat.land (Nat.sub (Nat.add b gHi) a) gHi) gHi
    | false => false

set_option maxRecDepth 100000 in
theorem geE_ok {a b p : Nat} {g : Nat → Nat} (h : geE a b = true) (ha : Bd 28 a g (2 ^ p)) (hp : p ≤ 198) :
    ∃ g', Bd 28 b g' (2 ^ Pb7) ∧ ∀ i, g i ≤ g' i := by
  have hw : W = 200 := by unfold W; rfl
  have hP : Pb7 = 129 := by unfold Pb7; rfl
  unfold geE at h
  cases h0 : Nat.beq b 0 with
  | true =>
    rw [h0] at h
    have hb := Nat.eq_of_beq_eq_true h0
    have ha0 : a = 0 := Nat.eq_of_beq_eq_true h
    subst hb; subst ha0
    refine ⟨fun _ => 0, ⟨Dg.zero W, fun _ => Nat.zero_le _, fun _ _ => rfl, by decide⟩, fun i => ?_⟩
    have := ha.dg i
    rw [show dig W 0 i = 0 from Dg.zero W i] at this
    omega
  | false =>
    rw [h0] at h
    cases h1 : Nat.beq (Nat.land b gLo) b with
    | false => rw [h1] at h; cases h
    | true =>
      rw [h1] at h
      have e1 := Nat.eq_of_beq_eq_true h1
      have dL : Dg W gLo fun i => if i < 224 then 2 ^ 129 - 1 else 0 := by
        unfold gLo; rw [← Nat.eq_of_beq_eq_true rp7_eq]
        exact rep_dg 224 (2 ^ 129 - 1)
          (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.pow_lt_pow_right (by decide) (by omega)))
      have dH : Dg W gHi fun i => if i < 224 then 2 ^ (W - 1) else 0 := by
        unfold gHi; rw [← Nat.eq_of_beq_eq_true rp7_eq]
        have := rep_dg 224 (2 ^ 199) (Nat.pow_lt_pow_right (by decide) (by omega))
        rw [hw] at this ⊢; exact this
      have db : ∀ i, dig W b i ≤ if i < 224 then 2 ^ 129 - 1 else 0 := by
        intro i
        have := dig_land W b gLo i
        rw [e1, dL i] at this
        rw [this]; exact Nat.and_le_right
      refine ⟨fun i => dig W b i, ⟨fun i => rfl, fun i => ?_, fun i hi => ?_, by decide⟩, fun i => ?_⟩
      · refine Nat.le_trans (db i) ?_
        split
        · rw [hP]; omega
        · exact Nat.zero_le _
      · have := db i
        rw [ite_eq_right (by omega)] at this; omega
      · have hlt : (2 : Nat) ^ p < 2 ^ (W - 1) := Nat.pow_lt_pow_right (by decide) (by omega)
        refine cmp_digits (w := W) (N := 224) (x := a) (y := b) (Hg := gHi) (by omega) ha.dg (fun i => rfl) dH (fun i => Nat.lt_of_le_of_lt (ha.le i) hlt)
          (fun i => ?_) (fun i hi => ha.z i (by omega)) h i
        refine Nat.lt_of_le_of_lt (db i) ?_
        split
        · exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.pow_lt_pow_right (by decide) (by omega))
        · exact Nat.two_pow_pos _

/-- Comparison of all entries. -/
noncomputable def ge8 : {n : Nat} → P (P Nat 3) n → P (P Nat 3) n → Bool
  | 0, a, b => match geE a.1.1.1 b.1.1.1, geE a.1.1.2 b.1.1.2, geE a.1.2.1 b.1.2.1, geE a.1.2.2 b.1.2.2,
      geE a.2.1.1 b.2.1.1, geE a.2.1.2 b.2.1.2, geE a.2.2.1 b.2.2.1, geE a.2.2.2 b.2.2.2 with
    | true, true, true, true, true, true, true, true => true
    | _, _, _, _, _, _, _, _ => false
  | _ + 1, a, b => match ge8 a.1 b.1 with | true => ge8 a.2 b.2 | false => false

theorem ge8_get {n : Nat} {a b : P (P Nat 3) n} (h : ge8 a b = true) (t j : Nat) (hj : j < 8) : geE ((a.get t).get j) ((b.get t).get j) = true := by
  induction n generalizing t with
  | zero =>
    unfold ge8 at h
    split at h
    · rename_i h0 h1 h2 h3 h4 h5 h6 h7
      match j, hj with
      | 0, _ => exact h0 | 1, _ => exact h4 | 2, _ => exact h2 | 3, _ => exact h6 | 4, _ => exact h1 | 5, _ => exact h5 | 6, _ => exact h3
      | 7, _ => exact h7
    · cases h
  | succ n ih =>
    have h1 : ge8 a.1 b.1 = true ∧ ge8 a.2 b.2 = true := by
      unfold ge8 at h
      cases h2 : ge8 a.1 b.1 with
      | false => rw [h2] at h; cases h
      | true => rw [h2] at h; exact ⟨rfl, h⟩
    show geE ((match Nat.beq (Nat.mod t 2) 0 with | true => P.get a.1 (Nat.div t 2) | false => P.get a.2 (Nat.div t 2) : P Nat 3).get j)
      ((match Nat.beq (Nat.mod t 2) 0 with | true => P.get b.1 (Nat.div t 2) | false => P.get b.2 (Nat.div t 2) : P Nat 3).get j) = true
    split
    · exact ih h1.1 _
    · exact ih h1.2 _

/-- Lists of blocks. -/
inductive Ges {n : Nat} : List (P (P Nat 3) n) → List (P (P Nat 3) n) → Prop
  | nil : Ges [] []
  | cons {Q Q' : P (P Nat 3) n} {l l' : List (P (P Nat 3) n)} : ge8 Q Q' = true → Ges l l' → Ges (Q :: l) (Q' :: l')

theorem Ges.get {n : Nat} {l l' : List (P (P Nat 3) n)} (h : Ges l l') : ∀ i, i < l'.length → ge8 (l.getD i (zP n)) (l'.getD i (zP n)) = true := by
  induction h with
  | nil => intro i hi; cases hi
  | cons h1 _ ih =>
    intro i hi
    cases i with
    | zero => exact h1
    | succ i => exact ih i (Nat.lt_of_succ_lt_succ hi)

/-- The stored blocks are upper bounds. -/
theorem VecP.ges {p n m : Nat} {L : List Nat} {Qs Qs' : List (P (P Nat 3) n)} {H : Nat → Fn} {e e' : Nat} (h : VecP p m L (VB Qs) H e)
    (hq : Ges Qs Qs') (hp : Nat.ble p 198 = true) (hL : (L.all fun j => Nat.blt (j / 8) Qs'.length) = true) (he : Nat.beq e e' = true) :
    VecS m L (VB Qs') H e' := by
  classical
  rw [← Nat.eq_of_beq_eq_true he]
  obtain ⟨G, hG⟩ := h
  have key : ∀ t < m, ∀ j ∈ L, ∃ g', Bd 28 (VB Qs' j t) g' (2 ^ Pb7) ∧ ∀ i, G t j i ≤ g' i := fun t ht j hj => by
    have h1 := Nat.le_of_ble_eq_true (List.all_eq_true.1 hL j hj)
    exact geE_ok (ge8_get (hq.get (j / 8) h1) t (j % 8) (by omega)) (hG t ht j hj).1 (Nat.le_of_ble_eq_true hp)
  refine ⟨fun t j => if h : t < m ∧ j ∈ L then (key t h.1 j h.2).choose else fun _ => 0, fun t ht j hj => ?_⟩
  simp only [ht, hj, and_self, dite_true]
  have h2 := (key t ht j hj).choose_spec
  exact ⟨h2.1, fun i => Nat.le_trans ((hG t ht j hj).2 i) (Nat.mul_le_mul_left _ (h2.2 i))⟩

end Chess.R7
