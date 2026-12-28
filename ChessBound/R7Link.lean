import ChessBound.R6Fin
import ChessBound.R7Card3
import ChessBound.R7Pair
/-!
# From the evaluated numbers to the number of boards of a pair of kings

The certificate of a machine (`Rel`) is a statement about the constants `c`, without the factors `φ n` for the types of the squares of the kings:
these depend on the number of officers only and go through both sides. So one certificate serves all groups of squares and both tables.

* `hC c K`: the values at the end for the constants `c`, in units of `2 ^ (- K)`;
* `ULe.baseC`: the exact values at the end are bounded by the small numbers of the certificate;
* `Run`: result of one evaluation, `S (VF7 ...) ≤ X`;
* `Run.of`: from the certificate and the evaluation.
-/

namespace Chess.R7
open Count R5 R6 DC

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

/-- The values with the factors `φ`. -/
def hF (φ : Nat → Nat) (c : Nat → Nat → Nat → Nat → Nat) (K n a b f : Nat) : Nat := φ n * hC c K n a b f

theorem hF_ok (φ : Nat → Nat) (c : Nat → Nat → Nat → Nat → Nat) (K : Nat) : EndOK (fun n a b f => φ n * c n a b f) (hF φ c K) (2 ^ K) := by
  intro n a b f
  have := Nat.mul_le_mul_left (φ n) (hC_ge c K n a b f)
  calc φ n * c n a b f * 2 ^ K = φ n * (2 ^ K * c n a b f) := by ac_rfl
    _ ≤ φ n * (8 ^ n * hC c K n a b f) := this
    _ = 8 ^ n * hF φ c K n a b f := by unfold hF; ac_rfl

theorem Hv_hF (φ : Nat → Nat) (c : Nat → Nat → Nat → Nat → Nat) (K : Nat) (π : PS) (i : Nat) :
    Hv (hF φ c K) π i = φ (i / 8) * Hv (hC c K) π i := by
  unfold Hv hF; split
  · rfl
  · rw [Nat.mul_zero]

theorem UU_scale (H : PS → Nat → Nat) (φ : Nat → Nat) (k : Nat) (π : PS) (κ : List Nat) (i : Nat) :
    UU (fun π i => φ (i / 8) * H π i) k π κ i = φ (i / 8) * UU H k π κ i := by
  induction k generalizing π κ with
  | zero => rfl
  | succ k ih =>
    simp only [UU, ih]
    exact S_mul_left _ _ _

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

/-! ## The files -/

/-- Conditions on the files of a pair: well formed, white pawns only (types 7 to 9) next to the file of `M`'s king. -/
def flB (F : Nat) (fl : Nat → Fr) : Bool :=
  (List.range 8).all fun d => (fl d).ok && (Nat.beq d (F + 1) || Nat.beq F (d + 1) || !(fl d).cs.any Cl.sp)

theorem flB_ok {F : Nat} {fl : Nat → Fr} (h : flB F fl = true) : FlOK7 fl := fun d hd => by
  have := List.all_eq_true.1 h d (List.mem_range.2 hd)
  rw [Bool.and_eq_true] at this; exact this.1

theorem flB_sp {F : Nat} {fl : Nat → Fr} (h : flB F fl = true) (k : Nat) {κ : List Nat} (hk : Adm7 fl k κ) : SpL F k κ := by
  induction k generalizing κ with
  | zero => exact hk
  | succ k ih =>
    cases κ with
    | nil => exact hk.elim
    | cons τ κ =>
      refine ⟨?_, ih hk.2⟩
      have h1 := List.all_eq_true.1 h (7 - k) (List.mem_range.2 (by omega))
      rw [Bool.and_eq_true] at h1
      simp only [spB, Bool.or_eq_true, Bool.and_eq_true]
      rcases hk.1 with h2 | ⟨_, h3, h4⟩
      · exact .inl (Nat.ble_eq_true_of_le h2)
      · refine .inr ⟨Nat.ble_eq_true_of_le h4, ?_⟩
        have := h1.2
        rw [h3] at this
        simpa using this

/-! ## One run -/

/-- The tables at the end contain the factors `φ` and the numbers of the certificate, divided by `2 ^ lam`. -/
def topOK (φ sg : Nat → Nat) (w lam : Nat) {n : Nat} (V : P Nat n) (T : P (P Nat 5) n) : Prop :=
  (∀ i, 28 ≤ i → φ i = 0) ∧ ∀ t < 2 ^ n, ((List.range 28).all fun i =>
    Nat.ble (φ i * (sg i * dig w (V.get t) i)) (2 ^ lam * (T.get t).get i)) = true

theorem topOK.le {φ sg : Nat → Nat} {w lam n : Nat} {V : P Nat n} {T : P (P Nat 5) n} (h : topOK φ sg w lam V T) (t i : Nat) :
    φ (i / 8) * (sg (i / 8) * dgT w V t (i / 8)) ≤ 2 ^ lam * topG T t i := by
  unfold topG
  by_cases hi : i < 224
  · rw [ite_eq_left hi]
    have h1 := List.all_eq_true.1 (h.2 (t % 2 ^ n) (Nat.mod_lt _ (Nat.two_pow_pos n))) (i / 8) (List.mem_range.2 (by omega))
    rw [get_mod, get_mod] at h1
    unfold dgT
    rw [ite_eq_left (by omega)]
    exact Nat.le_of_ble_eq_true h1
  · rw [h.1 (i / 8) (by omega), Nat.zero_mul]; exact Nat.zero_le _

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

/-- The exact value of the files `fl` from the evaluated one. -/
theorem Mach7.run {c : Nat → Nat → Nat → Nat → Nat} {K : Nat} {sg φ : Nat → Nat} {w lam n : Nat} {V : P Nat n} {B : Mch} {E E' : Nat}
    (M : Mach7 c K sg w V B E E') {T : P (P Nat 5) n} (hT : topOK φ sg w lam V T) {F : Nat} (hF : F < 8) {fl : Nat → Fr} (hfl : flB F fl = true)
    {e v X : Nat} (h : S (List.range 8) (fun i => HC7 B (topG T) fl 8 0 0 i) ≤ e * v) (hX : E' * 2 ^ lam * (e * v) / E ≤ X) :
    S (List.range 8) (fun s => VF7 (Hv (Chess.R7.hF φ c K)) fl 8 ⟨0, 0, 0, 0⟩ 0 s) ≤ X := by
  obtain ⟨⟨T0, hR, hI⟩, hE⟩ := M
  have h1 : ∀ i, E * VF7 (Hv (Chess.R7.hF φ c K)) fl 8 ⟨0, 0, 0, 0⟩ 0 i ≤ E' * 2 ^ lam * HC7 B (topG T) fl 8 0 0 i := fun i =>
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
        _ = _ := by rw [Nat.mul_assoc]) 0 i
  have h2 := S_mono (l := List.range 8) fun i _ => h1 i
  rw [S_mul_left, S_mul_left] at h2
  have h3 := Nat.le_trans h2 (Nat.mul_le_mul_left _ h)
  refine Nat.le_trans ?_ hX
  rw [Nat.le_div_iff_mul_le hE, Nat.mul_comm]
  exact h3

/-! ## A pair of kings -/

theorem div_ble {a d v : Nat} (h : Nat.ble a (v * d) = true) : a / d ≤ v :=
  Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; exact Nat.le_of_ble_eq_true h)

theorem S1_pair {DK F R df dr e z : Nat} {c : Nat → Nat → Nat → Nat → Nat} {K : Nat} {φ : Nat → Nat} {X Y v : Nat}
    (hT : TabS1 (ktyp F R) (ktyp df dr) fun n a b f => φ n * c n a b f)
    (hX : S (List.range 8) (fun s => VF7 (Hv (hF φ c K)) (fileS DK F R df dr (ktyp df dr)) 8 ⟨0, 0, 0, 0⟩ 0 s) ≤ X)
    (hY : S (List.range 8) (fun s => VF7 (Hv (hF φ c K)) (fileB DK F R df dr (ktyp df dr) e z) 8 ⟨0, 0, 0, 0⟩ 0 s) ≤ Y)
    (hs : (Nat.ble 1 DK && Nat.ble 2 z && Nat.ble 1 e && Nat.blt df 8 && Nat.blt dr 8) = true)
    (hv : Nat.ble (32 * z * EwB F R df dr e * X + 6 * EwS DK F R df dr (ktyp df dr) * Y)
      (v * (2 ^ 25 * 2 ^ K * z * EwS DK F R df dr (ktyp df dr) * EwB F R df dr e)) = true) :
    CardLE (PosS DK F R df dr) v := by
  simp only [Bool.and_eq_true] at hs
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hs
  exact (pairS (Nat.le_of_ble_eq_true h1) (Nat.le_of_ble_eq_true h4) (Nat.le_of_ble_eq_true h5) hT (hF_ok φ c K) (Nat.le_of_ble_eq_true h2)
    (Nat.le_of_ble_eq_true h3) (Nat.two_pow_pos K) hX hY).mono (fun _ h => h)
    (div_ble hv)

theorem S2_pair {DK F R df dr e z : Nat} {c : Nat → Nat → Nat → Nat → Nat} {K : Nat} {φ : Nat → Nat} {au : Nat → Au} {X Y ρ v : Nat}
    (hT : TabS2 (ktyp F R) (ktyp df dr) fun n a b f => φ n * c n a b f) (hA : AuOK DK df dr au)
    (hX : S (List.range 8) (fun s => VF7 (Hv (hF φ c K)) (fun f => fileP F R df dr f (au f)) 8 ⟨0, 0, 0, 0⟩ 0 s) ≤ X)
    (hY : S (List.range 8) (fun s => VF7 (Hv (hF φ c K)) (fileB2 F R df dr e z) 8 ⟨0, 0, 0, 0⟩ 0 s) ≤ Y)
    (hρ : S (pats DK (qs df dr)) (fun q => rT q.ty) ≤ ρ)
    (hs : (Nat.ble 1 DK && Nat.ble 2 z && Nat.ble 1 e && Nat.blt df 8 && Nat.blt dr 8) = true)
    (hv : Nat.ble (16 * z * EwB F R df dr e * X + 6 * z ^ 2 * EwP F R df dr * (ρ * Y))
      (v * (1600 * 2 ^ 20 * 2 ^ K * z * EwP F R df dr * EwB F R df dr e)) = true) :
    CardLE (PosP DK F R df dr) v := by
  simp only [Bool.and_eq_true] at hs
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hs
  exact (pairP (Nat.le_of_ble_eq_true h1) (Nat.le_of_ble_eq_true h4) (Nat.le_of_ble_eq_true h5) hT (hF_ok φ c K) (Nat.le_of_ble_eq_true h2)
    (Nat.le_of_ble_eq_true h3) (Nat.two_pow_pos K) hA hX hY hρ).mono (fun _ h => h)
    (div_ble hv)

end Chess.R7
