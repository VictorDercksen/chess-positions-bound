import ChessBound.E7Lump
/-!
# En passant: the colors of the pawns are changed on the files b, d, f, h

A target stands behind a white pawn on an even file (after a reflection of the board); the black pawn that can take it stands on a neighbouring, odd file. On the
odd files the letter `true` means a BLACK pawn. So the ten types of the contents of a file say "one white pawn", "the lower one of two is white" on an even
file, and the same for black on an odd file; digits, steps and programs stay as they are. `acE` is the step of the pawn state for such words.
-/

namespace Chess.R7.Ep
open Count R5 R6

/-- The real colors of a word on file `d`. -/
def fw (d : Nat) (w : List Bool) : List Bool := if d % 2 = 1 then w.map (!·) else w
def acE (d : Nat) (π : PS) (w : List Bool) : PS := act d π (fw d w)

/-- Values by the types of the files, with the pawn state (`UU` for these words). -/
def UUE (H : PS → Nat → Nat) : Nat → PS → List Nat → Nat → Nat
  | 0, π, _, i => H π i
  | k + 1, π, κ, i => S (tw (κ.headD 0)) fun w => UUE H k (acE (7 - k) π w) κ.tail i

/-- Exact value of the last `k` files. -/
def VFE (H : PS → Nat → Nat) (fl : Nat → Fr) : Nat → PS → Fn
  | 0, π => fun _ i => H π i
  | k + 1, π => fv7 (fl (7 - k)) fun w => VFE H fl k (acE (7 - k) π w)

theorem VFE_le (H : PS → Nat → Nat) {fl : Nat → Fr} (hf : FlOK7 fl) (k : Nat) (π : PS) (j i : Nat) :
    VFE H fl k π j i ≤ TT7 fl k (UUE H k π) j i := by
  induction k generalizing π j i with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    simp only [VFE, TT7]
    refine Nat.le_trans (file7_le (hf (7 - k) (by omega)) _ j i) (ET7_mono _ (fun τ _ j _ i => ?_) j i)
    refine Nat.le_trans (S_mono fun w _ => ih _ j i) ?_
    rw [S_TT7]
    exact Nat.le_refl _

theorem VFE_le_HC {H : PS → Nat → Nat} {B : Mch} {top : Nat → Nat → Nat} {fl : Nat → Fr} (hf : FlOK7 fl) {k t E E' : Nat} {π : PS}
    (h : ∀ κ, Adm7 fl k κ → ∀ i, E * UUE H k π κ i ≤ E' * CC B top k t κ i) (j i : Nat) :
    E * VFE H fl k π j i ≤ E' * HC7 B top fl k t j i := by
  refine Nat.le_trans (Nat.mul_le_mul_left E (VFE_le H hf k π j i)) ?_
  rw [HC7_eq, ← TT7_smul, ← TT7_smul]
  exact TT7_mono fl k h j i

/-- Part of the value of the last `k` files that belongs to the contents `R`. -/
def bpE (H : PS → Nat → Nat) (fl : Nat → Fr) : Nat → List (List Sh) → PS → Fn
  | 0, _, π => fun _ i => H π i
  | _ + 1, [], _ => fun _ _ => 0
  | k + 1, ys :: R, π => fp7 (fl (7 - k)) ys fun w => bpE H fl k R (acE (7 - k) π w)

theorem VFE_eq (H : PS → Nat → Nat) (fl : Nat → Fr) (hl : ∀ d < 8, (fl d).cs.length = 8) (k : Nat) (π : PS) (j i : Nat) :
    VFE H fl k π j i = S (pi (List.replicate k Cols)) fun R => bpE H fl k R π j i := by
  induction k generalizing π j i with
  | zero => simp [VFE, bpE, pi]
  | succ k ih =>
    simp only [VFE, bpE, List.replicate_succ, S_pi_cons]
    rw [fv7_eq _ (hl _ (by omega))]
    apply S_congr; intro ys _
    rw [S_fp7]
    refine congrArg (fun Φ => fp7 _ ys Φ j i) (funext fun w => funext fun j => funext fun i => ?_)
    exact ih _ _ _

theorem bpE_ge (H : PS → Nat → Nat) (fl : Nat → Fr) (co : Nat → List Sh) (J B g : Nat → Nat) (π : Nat → PS)
    (hπ : ∀ d < 8, π (d + 1) = acE d (π d) (wd (co d)))
    (hp : ∀ d < 8, FPth7 (fl d) (co d) (J d) (B d) (J (d + 1)) (B (d + 1)) (g d)) (k : Nat) (hk : k ≤ 8) :
    ((List.range k).map fun j => g (7 - j)).prod * H (π 8) (B 8) ≤
      bpE H fl k ((List.range k).reverse.map fun j => co (7 - j)) (π (8 - k)) (J (8 - k)) (B (8 - k)) := by
  induction k with
  | zero => simp [bpE]
  | succ k ih =>
    have e1 : (List.range (k + 1)).reverse.map (fun j => co (7 - j)) =
        co (7 - k) :: (List.range k).reverse.map fun j => co (7 - j) := by
      rw [List.range_succ, List.reverse_append]; rfl
    have e2 : ((List.range (k + 1)).map fun j => g (7 - j)).prod =
        ((List.range k).map fun j => g (7 - j)).prod * g (7 - k) := by
      rw [List.range_succ, List.map_append, List.prod_append]; simp
    rw [e1, e2]
    show _ ≤ fp7 (fl (7 - k)) (co (7 - k)) (fun w => bpE H fl k
      ((List.range k).reverse.map fun j => co (7 - j)) (acE (7 - k) (π (8 - (k + 1))) w)) (J (8 - (k + 1))) (B (8 - (k + 1)))
    have h1 := (hp (7 - k) (by omega)).ge fun w => bpE H fl k ((List.range k).reverse.map fun j => co (7 - j))
      (acE (7 - k) (π (7 - k)) w)
    rw [show 8 - (k + 1) = 7 - k by omega]
    refine Nat.le_trans ?_ h1
    have h2 := ih (by omega)
    rw [show 8 - k = 7 - k + 1 by omega, hπ (7 - k) (by omega)] at h2
    have h3 := Nat.mul_le_mul_left (g (7 - k)) h2
    refine Nat.le_trans (Nat.le_of_eq ?_) h3
    ac_rfl

end Chess.R7.Ep
