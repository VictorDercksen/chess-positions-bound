import ChessBound.R6Fin
/-!
# Certificate of a machine for given constants

`hC c K`: the values at the end for the constants `c`, in units of `2 ^ (- K)`; `ULe.baseC`: they are bounded by the small numbers of the certificate;
`Mach7`: what the certificate says.
-/

namespace Chess.R7
open Count R5 R6

/-! ## Values at the end -/

def hC (c : Nat → Nat → Nat → Nat → Nat) (K n a b f : Nat) : Nat := (2 ^ K * c n a b f + (8 ^ n - 1)) / 8 ^ n

theorem hC_ge (c : Nat → Nat → Nat → Nat → Nat) (K n a b f : Nat) : 2 ^ K * c n a b f ≤ 8 ^ n * hC c K n a b f := by
  unfold hC
  have hp : 0 < 8 ^ n := Nat.pow_pos (by decide)
  generalize 8 ^ n = p at *
  generalize 2 ^ K * c n a b f = x
  have h1 := Nat.lt_div_mul_add (a := x + (p - 1)) hp
  rw [Nat.mul_comm p]
  omega

theorem hC_le {c : Nat → Nat → Nat → Nat → Nat} {K n a b f y : Nat} (h : 2 ^ K * c n a b f ≤ 8 ^ n * y) : hC c K n a b f ≤ y := by
  unfold hC
  have hp : 0 < 8 ^ n := Nat.pow_pos (by decide)
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul hp, Nat.succ_mul, Nat.mul_comm y]
  omega

/-- The check for one class `q` of the final pawn state and `f` pairs. -/
def chkB (c : Nat → Nat → Nat → Nat → Nat) (K : Nat) (sg : Nat → Nat) (w : Nat) (T : Tab) {n : Nat} (U : P Nat n) (q f : Nat) : Bool :=
  (List.range 81).all fun x =>
    match look T ⟨x % 9, x / 9, f, q⟩ with
    | 0 => true
    | t + 1 =>
      let m := x % 9 + x / 9 + 2 + q
      let v := U.get t
      (List.range (33 - m)).all fun i => Nat.ble (2 ^ K * c i (x % 9) (x / 9) f) (8 ^ i * (sg i * dig w v i))

theorem ULe.baseC {c : Nat → Nat → Nat → Nat → Nat} {K : Nat} {T : Tab} {n : Nat} {U : P Nat n} {sg : Nat → Nat} {w : Nat} (UB : Mch)
    (h : ∀ q < 64, ((List.range 9).all fun f => chkB c K sg w T U q f) = true) :
    ULe (Hv (hC c K)) UB (fun t i => sg (i / 8) * dgT w U t (i / 8)) 0 T := by
  intro π t ht κ i
  show Hv (hC c K) π i ≤ sg (i / 8) * dgT w U t (i / 8)
  obtain ⟨ha, hb, hf, hq, hl⟩ := ht
  unfold Hv
  split
  · rename_i hh
    have h1 := List.all_eq_true.1 (h π.q hq) π.f (List.mem_range.2 (by omega))
    have h2 := List.all_eq_true.1 h1 (π.a + 9 * π.b) (List.mem_range.2 (by omega))
    have e1 : (π.a + 9 * π.b) % 9 = π.a := by omega
    have e2 : (π.a + 9 * π.b) / 9 = π.b := by omega
    simp only [e1, e2] at h2
    rw [show (⟨π.a, π.b, π.f, π.q⟩ : PS) = π from rfl, hl] at h2
    have h3 := List.all_eq_true.1 h2 (i / 8) (List.mem_range.2 (by omega))
    unfold dgT
    rw [ite_eq_left (by omega)]
    exact hC_le (Nat.le_of_ble_eq_true h3)
  · exact Nat.zero_le _

/-! ## A machine -/

theorem CC_mono {B : Mch} {v v' : Nat → Nat → Nat} (h : ∀ t i, v t i ≤ v' t i) (k t : Nat) (κ : List Nat) (i : Nat) :
    CC B v k t κ i ≤ CC B v' k t κ i := by
  induction k generalizing t κ with
  | zero => exact h t i
  | succ k ih => exact S_mono fun z _ => Nat.mul_le_mul_left _ (ih _ _)

theorem CC_smul (B : Mch) (v : Nat → Nat → Nat) (e k t : Nat) (κ : List Nat) (i : Nat) :
    CC B (fun t i => e * v t i) k t κ i = e * CC B v k t κ i := by
  induction k generalizing t κ with
  | zero => rfl
  | succ k ih =>
    simp only [CC, ih]
    rw [← S_mul_left]
    apply S_congr; intro z _; ac_rfl

/-- One machine: its certificate for the constants `c`. `N`: size of the table of the values at the end. -/
structure Mach7 (c : Nat → Nat → Nat → Nat → Nat) (K : Nat) (sg : Nat → Nat) (w : Nat) {n : Nat} (V : P Nat n) (B : Mch) (E E' : Nat) : Prop where
  rel : ∃ T, Rel (Hv (hC c K)) B (fun t i => sg (i / 8) * dgT w V t (i / 8)) 8 T (fun t => [(1, t)]) E E' ∧ Ix T ⟨0, 0, 0, 0⟩ 0
  pos : 0 < E

theorem Mach7.of {c : Nat → Nat → Nat → Nat → Nat} {K : Nat} {sg : Nat → Nat} {w n : Nat} {V : P Nat n} {B : Mch} {E E' : Nat} {T : Tab}
    (h : Rel (Hv (hC c K)) B (fun t i => sg (i / 8) * dgT w V t (i / 8)) 8 T (fun t => [(1, t)]) E E')
    (hT : Nat.beq (look T ⟨0, 0, 0, 0⟩) 1 = true) (hE : Nat.blt 0 E = true) : Mach7 c K sg w V B E E' :=
  ⟨⟨T, h, by decide, by decide, by decide, by decide, Nat.eq_of_beq_eq_true hT⟩, Nat.le_of_ble_eq_true hE⟩

/-- `Rel.step'` for any constants. -/
theorem _root_.Chess.R6.Rel.step7 {h : Nat → Nat → Nat → Nat → Nat} {B : Mch} {top : Nat → Nat → Nat} {k k' d m n n' p g f E E' : Nat} {T T' : Tab}
    {rows : P Row n} {rr : P Nat n} {rr' : P Nat n'} {A : Nat → List (Nat × Nat)} (hR : Rel (Hv h) B top k T' A E E')
    (hd : Nat.beq d (7 - k) = true) (hk : Nat.beq k' (k + 1) = true) (hT : TabOK d m T T' rows rr rr')
    (hB : ∀ t < m, ((List.range 10).all fun τ => cmpL p g f (flatA A (selR (rows.get t) τ)) (B d t τ)) = true) :
    Rel (Hv h) B top k' T (fun t => [(1, t)]) (g * E) (E' * f) := by
  cases Nat.eq_of_beq_eq_true hd
  cases Nat.eq_of_beq_eq_true hk
  exact hR.step (Hv_dead h) hT fun t ht τ hτ => List.all_eq_true.1 (hB t ht) τ (List.mem_range.2 hτ)

end Chess.R7
