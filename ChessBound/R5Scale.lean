import ChessBound.R5Eval
/-!
# Scaling of the values at the end

The evaluation starts from `2 ^ 24` times the constants, so that the digits do not become too small. The value function is
linear in the values at the end.
-/

namespace Chess.R5
open Count

theorem vc_smul (e : Nat) (cs : List Cell) (Φ : List Bool → Nat → Nat) (w : List Bool) (i : Nat) :
    vc (fun w i => e * Φ w i) cs w i = e * vc Φ cs w i := by
  induction cs generalizing w i with
  | nil => rfl
  | cons c cs ih =>
    simp only [vc]
    rw [← dOp_smul]
    congr 1
    · funext j; exact ih w j
    · funext j; rw [ih, ih, Nat.mul_add]
    · funext j; exact ih _ j

theorem fileVal_smul (e : Nat) (k : Bool) (cs : List Cell) (Φ : List Bool → Nat → Nat) (i : Nat) :
    fileVal k cs (fun w i => e * Φ w i) i = e * fileVal k cs Φ i := by
  unfold fileVal
  cases k with
  | false => exact vc_smul e cs Φ [] i
  | true =>
    simp only [ite_true]
    rw [← dOut_smul]
    congr 1
    funext j
    rw [← vc_smul]
    congr 1
    funext w j; exact dIn_smul e (Φ w) j

theorem VF_smul (e : Nat) (H : PS → Nat → Nat) (fl : Nat → Bool × List Cell) (k : Nat) (π : PS) (i : Nat) :
    VF (fun π i => e * H π i) fl k π i = e * VF H fl k π i := by
  induction k generalizing π i with
  | zero => rfl
  | succ k ih =>
    simp only [VF]
    rw [← fileVal_smul]
    congr 1
    funext w j; exact ih _ j

/-- The constants for the evaluation. -/
def hX (n a b f : Nat) : Nat := Nat.mul 16777216 (hh n a b f)

theorem Hv_hX : Hv hX = fun π i => 2 ^ 24 * Hv hh π i := by
  funext π i
  unfold Hv hX
  split
  · rfl
  · rfl

theorem VF_hX (fl : Nat → Bool × List Cell) (l : List Nat) (k : Nat) (π : PS) :
    S l (fun s => VF (Hv hX) fl k π s) = 2 ^ 24 * S l (fun s => VF (Hv hh) fl k π s) := by
  rw [← S_mul_left, Hv_hX]
  apply S_congr; intro i _
  exact VF_smul _ _ _ _ _ _

end Chess.R5
