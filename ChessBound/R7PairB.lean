import ChessBound.R7PatN
/-!
# Two checkers, the larger factor for all shapes

For pairs of kings with few boards: the factor for shapes that are bad in one color is used for all shapes. This loses 5 to 15 percent of the pair and saves the
two runs for the surplus.
-/

namespace Chess.R7
open Count R5 R6 DC

theorem VF7_zero (fl : Nat → Fr) (k : Nat) (π : PS) (j i : Nat) : VF7 (fun _ _ => 0) fl k π j i = 0 := by
  induction k generalizing π j i with
  | zero => rfl
  | succ k ih =>
    have e : (fun w => VF7 (fun _ _ => 0) fl k (act (7 - k) π w)) = fun w j i => 0 * VF7 (fun _ _ => 0) fl k (act (7 - k) π w) j i := by
      funext w j i; rw [ih, Nat.zero_mul]
    show fv7 (fl (7 - k)) (fun w => VF7 (fun _ _ => 0) fl k (act (7 - k) π w)) j i = 0
    rw [e, fv7_smul, Nat.zero_mul]

theorem Hv_zero (B : Nat → Nat) (c : Nat → Nat → Nat → Nat → Nat) (K : Nat) : Hv (hF (fun n => B n - B n) c K) = fun _ _ => 0 := by
  have h : hF (fun n => B n - B n) c K = fun _ _ _ _ => 0 := by
    funext n a b f; show (B n - B n) * _ = 0; rw [Nat.sub_self, Nat.zero_mul]
  rw [h]; funext π i; unfold Hv; simp

theorem TabN2.big {tm td : Nat} {Fa B : Nat → Nat} {c : Nat → Nat → Nat → Nat → Nat} (h : TabN2 tm td Fa B c) (hB : ∀ n, Fa n ≤ B n) : TabN2 tm td B B c :=
  fun ty l mk cc a b f h1 h2 h3 h4 h5 h6 h7 h8 => by
    refine Nat.le_trans (h ty l mk cc a b f h1 h2 h3 h4 h5 h6 h7 h8) ?_
    refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ?_)))
    split
    · exact Nat.le_refl _
    · exact hB _

theorem facL_le {L LB : List (List (List Nat))} (hL : (L.all fun x => x.all fun y => Nat.ble y.length 28) = true) {g td : Nat}
    (h : ((List.range 28).all fun n => Nat.ble (facL L g td n) (facL LB g td n)) = true) (n : Nat) : facL L g td n ≤ facL LB g td n := by
  rcases Nat.lt_or_ge n 28 with h1 | h1
  · exact Nat.le_of_ble_eq_true (List.all_eq_true.1 h n (List.mem_range.2 h1))
  · rw [facL_big hL g td n h1]; exact Nat.zero_le _

theorem N2B_pair {DK F R df dr z e K v ρ : Nat} {L LB : List (List (List Nat))} {g : Nat} {c : Nat → Nat → Nat → Nat → Nat} {au : Nat → Au}
    {X U : Nat} (hT : TabN2 (ktyp F R) (ktyp df dr) (facL L g (ktyp df dr)) (facL LB g (ktyp df dr)) c) (hA : AuOK DK df dr au)
    (hL : (L.all fun x => x.all fun y => Nat.ble y.length 28) = true)
    (hB : ((List.range 28).all fun n => Nat.ble (facL L g (ktyp df dr) n) (facL LB g (ktyp df dr) n)) = true)
    (hX : S (List.range 8) (fun s => VF7 (Hv (hF (facL LB g (ktyp df dr)) c K)) (fun f => fileP F R df dr f (au f)) 8 ⟨0, 0, 0, 0⟩ 0 s) ≤ X)
    (hU : S (List.range 8) (fun s => VF7 (Hv (hF (facL LB g (ktyp df dr)) c K)) (fileB2 F R df dr e z) 8 ⟨0, 0, 0, 0⟩ 0 s) ≤ U)
    (hρ : S (pats DK (qs df dr)) (fun q => rT q.ty) ≤ ρ)
    (hs : (Nat.blt df 8 && Nat.blt dr 8 && Nat.ble 2 z && Nat.ble 1 e && Nat.ble 1 DK) = true)
    (hv : Nat.ble (16 * z * EwB F R df dr e * X + 6 * z ^ 2 * EwP F R df dr * (ρ * U))
      (v * (1600 * 2 ^ 20 * 2 ^ K * z * EwP F R df dr * EwB F R df dr e)) = true) :
    CardLE (PosP DK F R df dr) v := by
  simp only [Bool.and_eq_true] at hs
  obtain ⟨⟨⟨⟨h1, h2⟩, h5⟩, h6⟩, h7⟩ := hs
  have h0 : ∀ fl : Nat → Fr, S (List.range 8) (fun s => VF7 (Hv (hF (fun n => facL LB g (ktyp df dr) n - facL LB g (ktyp df dr) n) c K)) fl 8 ⟨0, 0, 0, 0⟩ 0 s) ≤ 0 := by
    intro fl
    rw [Hv_zero, S_congr (g := fun _ => 0) fun s _ => VF7_zero fl 8 _ 0 s, S_zero]; exact Nat.le_refl _
  exact (pairN3 (p := 1) (q := 1) (Nat.le_of_ble_eq_true h7) (Nat.le_of_ble_eq_true h1) (Nat.le_of_ble_eq_true h2) (hT.big (facL_le hL hB)) (by decide) (by decide)
    (Nat.le_of_ble_eq_true h5) (Nat.le_of_ble_eq_true h6) hA hX (h0 _) (h0 _) hU hρ).mono (fun _ h => h) (div_ble (by
      simpa only [Nat.mul_one, Nat.mul_zero, Nat.add_zero] using hv))

end Chess.R7
