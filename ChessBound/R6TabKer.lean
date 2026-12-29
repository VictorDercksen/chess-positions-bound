import ChessBound.R5TableKer
import ChessBound.R6TabCls
/-!
# Table for typed squares, part 2: the check for the kernel

The rows are those of `R5TableKer`, with any table `P` for the letters of `M`; the columns `X` (letters of `D`) are the tables that
exist already. All conditions for one number of officers are given by a list `T` of rows of indices. The factors for the three groups
of squares of `M`'s king are digits of ONE number `LVq`, so one comparison serves all types of `M`'s king.
-/

namespace Chess.R5.T.Typ
open Count

set_option exponentiation.threshold 1000000

/-! ## Rows for any table -/

noncomputable def cfP (P : List Nat) (F k E : Nat) : Nat := if F < 16 ∧ E < 9 then nth P 0 k / Zb ^ (16 * E + F) % Zb else 0

noncomputable def chkP0 (P : List Nat) : Bool :=
  Nat.ble P.length 225 && P.all fun x => Nat.blt x (Zb ^ 144) && (List.range 144).all fun d => Nat.blt (x / Zb ^ d % Zb) (2 ^ 32)

theorem cfP_16 (P : List Nat) (F k E : Nat) (h : 16 ≤ F) : cfP P F k E = 0 := by unfold cfP; exact ite_eq_right (by omega)

theorem P_ok {P : List Nat} (h : chkP0 P = true) (k : Nat) :
    nth P 0 k < Zb ^ 144 ∧ ∀ d < 144, nth P 0 k / Zb ^ d % Zb < 2 ^ 32 := by
  unfold chkP0 at h
  rw [Bool.and_eq_true, List.all_eq_true] at h
  rcases nth_mem P 0 k with h1 | h1
  · have := h.2 _ h1
    rw [Bool.and_eq_true, Nat.blt_eq, List.all_eq_true] at this
    exact ⟨this.1, fun d hd => by have := this.2 d (List.mem_range.2 hd); rwa [Nat.blt_eq] at this⟩
  · rw [h1]
    exact ⟨Nat.pow_pos (by decide), fun d _ => by simp⟩

theorem cfP_lt {P : List Nat} (h : chkP0 P = true) (F k E : Nat) : cfP P F k E < 2 ^ 32 := by
  unfold cfP
  split
  · exact (P_ok h k).2 _ (by omega)
  · decide

noncomputable def pkP (P : List Nat) (v s : Nat) : Nat :=
  Sr (ent (tri v)) fun y => cnd1 (Nat.beq y.2.2 s) (Nat.mul y.1 (nth P 0 (ix y.2.1)))

noncomputable def PMp (P : List Nat) (v s E : Nat) : List Nat := dgs 16 (Nat.mod (Nat.div (pkP P v s) (Nat.pow Zb16 E)) Zb16)

theorem PMp_dig (P : List Nat) (v s E F : Nat) (hF : F < 16) : nth (PMp P v s E) 0 F = pkP P v s / Zb ^ (16 * E + F) % Zb := by
  unfold PMp
  rw [(dgs_ok 16 _).2 F hF]
  show pkP P v s / (Zb ^ 16) ^ E % Zb ^ 16 / Zb ^ F % Zb = _
  rw [← Nat.pow_mul]
  generalize pkP P v s = x
  have h1 : (16 : Nat) = F + (1 + (15 - F)) := by omega
  rw [Nat.pow_add Zb (16 * E) F, ← Nat.div_div_eq_div_mul]
  generalize x / Zb ^ (16 * E) = y
  rw [show Zb ^ 16 = Zb ^ F * (Zb * Zb ^ (15 - F)) by rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega,
    Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod]

theorem PMp_ok {P : List Nat} (h : chkP0 P = true) {v s E F : Nat} (hv : v < 225) (hE : E < 9) (hF : F < 16) :
    nth (PMp P v s E) 0 F = PM (cfP P) (tri v) s F E := by
  rw [PMp_dig P v s E F hF]
  have e1 : pkP P v s = S (List.range 144) fun d =>
      (S (ent (tri v)) fun y => if y.2.2 = s then y.1 * (nth P 0 (ix y.2.1) / Zb ^ d % Zb) else 0) * Zb ^ d := by
    unfold pkP
    rw [Sr_eq]
    simp only [← S_mul_right]
    rw [S_comm]
    apply S_congr; intro y _
    rw [cnd1_eq _ _ (beq_iff y.2.2 s)]
    by_cases h1 : y.2.2 = s
    · simp only [ite_eq_left h1]
      show y.1 * _ = _
      simp only [Nat.mul_assoc]
      rw [S_mul_left, ← num_digits Zb 144 _ (P_ok h _).1]
    · simp only [ite_eq_right h1, Nat.zero_mul, S_zero]
  have e2 : pkP P v s = S (List.range 144) fun d => (if d < 144 then
      (S (ent (tri v)) fun y => if y.2.2 = s then y.1 * (nth P 0 (ix y.2.1) / Zb ^ d % Zb) else 0) else 0) * Zb ^ d := by
    rw [e1]; apply S_congr; intro d hd; rw [ite_eq_left (List.mem_range.1 hd)]
  rw [e2, digits_range _ Zb, ite_eq_left (by omega), ite_eq_left (by omega)]
  · unfold PM
    apply S_congr; intro y _
    unfold cfP
    simp only [ite_eq_left (show F < 16 ∧ E < 9 from ⟨hF, hE⟩)]
  · intro d
    split
    · rename_i hd
      have h1 : (S (ent (tri v)) fun y => if y.2.2 = s then y.1 * (nth P 0 (ix y.2.1) / Zb ^ d % Zb) else 0) ≤
          S (ent (tri v)) fun y => y.1 * (2 ^ 32 - 1) := by
        apply S_mono; intro y _
        split
        · apply Nat.mul_le_mul_left
          have := (P_ok h (ix y.2.1)).2 d hd; omega
        · exact Nat.zero_le _
      rw [S_mul_right] at h1
      have h2 := Nat.le_trans (S_ent_w (tri v)) (Nat.pow_le_pow_right (n := 2) (by decide) (sz_le v hv))
      have h3 := Nat.mul_le_mul_right (2 ^ 32 - 1) h2
      exact Nat.lt_of_le_of_lt (Nat.le_trans h1 h3) (by decide)
    · decide
noncomputable def Uq (P : List Nat) (X : List (List Nat)) (p v E : Nat) : Nat :=
  Sr (List.range (p + 1)) fun s => dot (PMp P v s E) (nth X [] s)

noncomputable def Udq (P : List Nat) (X : List (List Nat)) (p v : Nat) : List (List Nat) :=
  (List.range 9).map fun E => (List.range 9).map fun e => blk (Uq P X p v E) e

theorem Uq_eq {P : List Nat} {X : List (List Nat)} {m : Nat} (hX : XOk X m) (hc : chkP0 P = true) {v E : Nat} (hv : v < 225)
    (hE : E < 9) : Uq P X (sz v) v E =
      S (List.range 9) fun e => (S (List.range 225) fun j => uval (cfP P) wf m v E e j * B ^ j) * CC ^ e := by
  rw [← U_eq (cfP P) wf (cfP_16 P)]
  unfold Uq
  rw [Sr_eq]
  apply S_congr; intro s hs
  rw [List.mem_range] at hs
  rw [dot_eq (PMp P v s E) _ 16 (dgs_ok _ _).1]
  apply S_congr; intro F hF
  rw [List.mem_range] at hF
  rw [PMp_ok hc hv hE hF]
  rw [hX s (by have := sz_le v hv; omega) F hF]


end Chess.R5.T.Typ
