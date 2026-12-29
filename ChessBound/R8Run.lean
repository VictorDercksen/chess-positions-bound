import ChessBound.R7Link
import ChessBound.R7Step
/-!
# The value of a run with several first states

As `Mach7.run`, `VecS.fin`; the first states are `2 j` for `j` in a list `J`.
-/

namespace Chess.R7.V
open Count R5 R6

theorem finJ {p m : Nat} {L : List Nat} {V : Nat → Nat → Nat} {H : Nat → Fn} {e v : Nat} (h : VecP p m L V H e) (hm : 0 < m) {J : List Nat}
    (hj : (J.all fun j => L.contains (2 * j)) = true) (hv : S J (fun j => dsum7 (V (2 * j) 0)) = v) :
    S J (fun j => S (List.range 8) fun i => H 0 (2 * j) i) ≤ e * v := by
  rw [← hv, ← S_mul_left]
  exact S_mono fun j h1 => VecS.fin h hm (List.contains_iff_mem.1 (List.all_eq_true.1 hj j h1)) rfl

/-- The exact value of the files `fl` from the evaluated one. -/
theorem runJ {c : Nat → Nat → Nat → Nat → Nat} {K : Nat} {sg φ : Nat → Nat} {w lam n : Nat} {V : P Nat n} {B : Mch} {E E' : Nat}
    (M : Mach7 c K sg w V B E E') {T : P (P Nat 5) n} (hT : topOK φ sg w lam V T) {F : Nat} (hF : F < 8) {fl : Nat → Fr} (hfl : flB F fl = true)
    {e v X : Nat} {J : List Nat} (h : S J (fun j => S (List.range 8) fun i => HC7 B (topG T) fl 8 0 (2 * j) i) ≤ e * v) (hX : E' * 2 ^ lam * (e * v) / E ≤ X) :
    S J (fun j => S (List.range 8) fun s => VF7 (Hv (Chess.R7.hF φ c K)) fl 8 ⟨0, 0, 0, 0⟩ (2 * j) s) ≤ X := by
  obtain ⟨⟨T0, hR, hI⟩, hE⟩ := M
  have h1 : ∀ j i, E * VF7 (Hv (Chess.R7.hF φ c K)) fl 8 ⟨0, 0, 0, 0⟩ j i ≤ E' * 2 ^ lam * HC7 B (topG T) fl 8 0 j i := fun j i =>
    VF7_le_HC (flB_ok hfl) (fun κ hκ i => by
      have h2 := hR F hF _ 0 hI κ (flB_sp hfl 8 hκ) i
      rw [S_cons, S_nil, Nat.one_mul, Nat.add_zero] at h2
      have e1 : Hv (Chess.R7.hF φ c K) = fun π i => φ (i / 8) * Hv (hC c K) π i := by funext π i; exact Hv_hF φ c K π i
      rw [e1, UU_scale]
      have h3 : φ (i / 8) * CC B (fun t i => sg (i / 8) * dgT w V t (i / 8)) 8 0 κ i ≤ 2 ^ lam * CC B (topG T) 8 0 κ i := by
        rw [CC_scale B (dgT w V) sg, ← CC_smul B (topG T)]
        have := CC_scale B (dgT w V) (fun i => φ i * sg i) 8 0 κ i
        rw [show φ (i / 8) * (sg (i / 8) * CC B (dgT w V) 8 0 κ (i / 8)) = φ (i / 8) * sg (i / 8) * CC B (dgT w V) 8 0 κ (i / 8) by
          rw [Nat.mul_assoc], ← this]
        exact CC_mono (fun t i => by rw [Nat.mul_assoc]; exact hT.le t i) 8 0 κ i
      calc E * (φ (i / 8) * UU (Hv (hC c K)) 8 ⟨0, 0, 0, 0⟩ κ i) = φ (i / 8) * (E * UU (Hv (hC c K)) 8 ⟨0, 0, 0, 0⟩ κ i) := by ac_rfl
        _ ≤ φ (i / 8) * (E' * CC B (fun t i => sg (i / 8) * dgT w V t (i / 8)) 8 0 κ i) := Nat.mul_le_mul_left _ h2
        _ = E' * (φ (i / 8) * CC B (fun t i => sg (i / 8) * dgT w V t (i / 8)) 8 0 κ i) := by ac_rfl
        _ ≤ E' * (2 ^ lam * CC B (topG T) 8 0 κ i) := Nat.mul_le_mul_left _ h3
        _ = _ := by rw [Nat.mul_assoc]) j i
  have h2 := S_mono (l := J) fun j _ => S_mono (l := List.range 8) fun i _ => h1 (2 * j) i
  simp only [S_mul_left] at h2
  have h3 := Nat.le_trans h2 (Nat.mul_le_mul_left _ h)
  refine Nat.le_trans ?_ hX
  rw [Nat.le_div_iff_mul_le hE, Nat.mul_comm]
  exact h3

end Chess.R7.V
