import ChessBound.R9Cert
import ChessBound.R9Path
/-!
# One run for files with marks of both colors

`BW φ B B'` is the machine of the evaluation: on the files with `φ d = true` the letters are changed and the types 7 to 9 are those with a black pawn, the
types 10 to 12 of the certificate.
-/

namespace Chess.R7.W
open Count R5 R6

/-- The machine of an evaluation. -/
def BW (φ : Nat → Bool) (B B' : Mch) : Mch := fun d => bif φ d then B' d else B d

/-- `B` and `B'` agree for the types without a mark. -/
def Eq7 (B B' : Mch) : Prop := ∀ d t, ∀ τ < 7, B' d t τ = B d t τ

def ty (b : Bool) (τ : Nat) : Nat := if b = true ∧ 7 ≤ τ then τ + 3 else τ
def tyL (φ : Nat → Bool) : Nat → List Nat → List Nat
  | 0, κ => κ
  | _ + 1, [] => []
  | k + 1, τ :: κ => ty (φ (7 - k)) τ :: tyL φ k κ

theorem S_ty (b : Bool) (τ : Nat) (hτ : τ < 10) (f : List Bool → Nat) :
    S (tw τ) (fun w => f (if b then w.map (!·) else w)) = S (C.tw3 (ty b τ)) f := by
  unfold ty C.tw3
  cases b with
  | false => simp [hτ]
  | true =>
    simp only [true_and, ite_true]
    by_cases h : 7 ≤ τ
    · rw [ite_eq_left h, ite_eq_right (by omega), show τ + 3 - 3 = τ by omega, S_map]
    · rw [ite_eq_right h, ite_eq_left hτ]
      have : tw τ = Wd τ := by unfold tw; exact ite_eq_left (by omega)
      rw [this]; exact Ep.S_Wd_not τ f

theorem UUW_tyL (φ : Nat → Bool) (H : PS → Nat → Nat) (k : Nat) (π : PS) (κ : List Nat) (hl : κ.length = k) (hκ : ∀ τ ∈ κ, τ < 10) (i : Nat) :
    UUW φ H k π κ i = C.UU3 H k π (tyL φ k κ) i := by
  induction k generalizing π κ with
  | zero => rfl
  | succ k ih =>
    cases κ with
    | nil => simp at hl
    | cons τ κ =>
      simp only [UUW, C.UU3, tyL, List.headD_cons, List.tail_cons]
      rw [← S_ty (φ (7 - k)) τ (hκ τ List.mem_cons_self) fun w => C.UU3 H k (act (7 - k) π w) (tyL φ k κ) i]
      apply S_congr; intro w _
      rw [ih _ κ (by simpa using hl) fun τ h => hκ τ (List.mem_cons_of_mem _ h)]
      rfl

theorem BW_ty {φ : Nat → Bool} {B B' : Mch} (h : Eq7 B B') (d t τ : Nat) (hτ : τ < 10) : BW φ B B' d t τ = C.mrg B B' d t (ty (φ d) τ) := by
  unfold BW C.mrg ty
  cases φ d with
  | false => simp [hτ]
  | true =>
    simp only [Bool.cond_true, true_and]
    by_cases h7 : 7 ≤ τ
    · rw [ite_eq_left h7, ite_eq_right (by omega), show τ + 3 - 3 = τ by omega]
    · rw [ite_eq_right h7, ite_eq_left hτ]; exact h d t τ (by omega)

theorem CC_tyL {φ : Nat → Bool} {B B' : Mch} (h : Eq7 B B') (v : Nat → Nat → Nat) (k t : Nat) (κ : List Nat) (hl : κ.length = k) (hκ : ∀ τ ∈ κ, τ < 10) (i : Nat) :
    CC (BW φ B B') v k t κ i = CC (C.mrg B B') v k t (tyL φ k κ) i := by
  induction k generalizing t κ with
  | zero => rfl
  | succ k ih =>
    cases κ with
    | nil => simp at hl
    | cons τ κ =>
      simp only [CC, tyL, List.headD_cons, List.tail_cons]
      rw [BW_ty h _ _ _ (hκ τ List.mem_cons_self)]
      apply S_congr; intro z _
      rw [ih _ κ (by simpa using hl) fun τ h => hκ τ (List.mem_cons_of_mem _ h)]

/-- Conditions on the files: marks for the letter `true` stand next to `F` on the files with the real colors, next to `D` on the others. -/
def flB (φ : Nat → Bool) (F D : Nat) (fl : Nat → Fr) : Bool :=
  (List.range 8).all fun d => Ep.okF (fl d) && (!(fl d).cs.any Cl.sp ||
    (bif φ d then Nat.beq (d + 1) D || Nat.beq d (D + 1) else Nat.beq (d + 1) F || Nat.beq d (F + 1)))

theorem flB_ok {φ : Nat → Bool} {F D : Nat} {fl : Nat → Fr} (h : flB φ F D fl = true) : Ep.FlOK7 fl := fun d hd => by
  have := List.all_eq_true.1 h d (List.mem_range.2 hd)
  rw [Bool.and_eq_true] at this; exact this.1

theorem Adm7_len {fl : Nat → Fr} (k : Nat) {κ : List Nat} (h : Ep.Adm7 fl k κ) : κ.length = k ∧ ∀ τ ∈ κ, τ < 10 := by
  induction k generalizing κ with
  | zero => cases h; simp
  | succ k ih =>
    cases κ with
    | nil => exact h.elim
    | cons τ κ =>
      have := ih h.2
      refine ⟨by simp [this.1], fun x hx => ?_⟩
      cases hx with
      | head => rcases h.1 with h2 | ⟨_, h4, _⟩ <;> omega
      | tail _ hx => exact this.2 x hx

theorem flB_sp {φ : Nat → Bool} {F D : Nat} {fl : Nat → Fr} (h : flB φ F D fl = true) (k : Nat) {κ : List Nat} (hk : Ep.Adm7 fl k κ) :
    C.SpL F D k (tyL φ k κ) := by
  induction k generalizing κ with
  | zero => exact hk
  | succ k ih =>
    cases κ with
    | nil => exact hk.elim
    | cons τ κ =>
      refine ⟨?_, ih hk.2⟩
      have h1 := List.all_eq_true.1 h (7 - k) (List.mem_range.2 (by omega))
      rw [Bool.and_eq_true] at h1
      unfold ty C.spB C.okW C.okK
      rcases hk.1 with h2 | ⟨h3, h4, _⟩
      · rw [ite_eq_right (by omega), show Nat.blt τ 7 = true from Nat.ble_eq_true_of_le (by omega), show Nat.blt τ 13 = true from Nat.ble_eq_true_of_le (by omega),
          show Nat.blt τ 10 = true from Nat.ble_eq_true_of_le (by omega)]; rfl
      · have h5 := h1.2
        rw [h3] at h5
        cases hf : φ (7 - k) with
        | false =>
          rw [hf] at h5
          simp only [Bool.not_true, Bool.false_or, Bool.cond_false] at h5
          rw [ite_eq_right (by simp), show Nat.blt τ 13 = true from Nat.ble_eq_true_of_le (by omega),
            show Nat.blt τ 10 = true from Nat.ble_eq_true_of_le (by omega), Bool.or_assoc, h5]; simp
        | true =>
          rw [hf] at h5
          simp only [Bool.not_true, Bool.false_or, Bool.cond_true] at h5
          by_cases h7 : 7 ≤ τ
          · rw [ite_eq_left ⟨rfl, h7⟩, show Nat.blt (τ + 3) 13 = true from Nat.ble_eq_true_of_le (by omega), Nat.ble_eq_true_of_le (by omega : 10 ≤ τ + 3),
              Bool.or_assoc (Nat.blt (τ + 3) 10), h5]; simp
          · rw [ite_eq_right (by omega), show Nat.blt τ 7 = true from Nat.ble_eq_true_of_le (by omega), show Nat.blt τ 13 = true from Nat.ble_eq_true_of_le (by omega),
              show Nat.blt τ 10 = true from Nat.ble_eq_true_of_le (by omega)]; rfl

/-- The exact value of the files `fl` from the evaluated one. -/
theorem Mach7.run {c : Nat → Nat → Nat → Nat → Nat} {K : Nat} {sg φ : Nat → Nat} {w lam n : Nat} {V : P Nat n} {B B' : Mch} {E E' : Nat}
    (M : C.Mach7 c K sg w V (C.mrg B B') E E') (h7 : Eq7 B B') {T : P (P Nat 5) n} (hT : topOK φ sg w lam V T) {F D : Nat} (hF : F < 8) (hD : D < 8)
    {ψ : Nat → Bool} {fl : Nat → Fr} (hfl : flB ψ F D fl = true)
    {e v X : Nat} (h : S (List.range 8) (fun i => Ep.HC7 (BW ψ B B') (topG T) fl 8 0 0 i) ≤ e * v) (hX : E' * 2 ^ lam * (e * v) / E ≤ X) :
    S (List.range 8) (fun s => VFM ψ (Hv (Chess.R7.hF φ c K)) fl 8 ⟨0, 0, 0, 0⟩ 0 s) ≤ X := by
  obtain ⟨⟨T0, hR, hI⟩, hE⟩ := M
  have h1 : ∀ i, E * VFM ψ (Hv (Chess.R7.hF φ c K)) fl 8 ⟨0, 0, 0, 0⟩ 0 i ≤ E' * 2 ^ lam * Ep.HC7 (BW ψ B B') (topG T) fl 8 0 0 i := fun i =>
    VFM_le_HC ψ (flB_ok hfl) (fun κ hκ i => by
      obtain ⟨hl, hκ10⟩ := Adm7_len 8 hκ
      rw [UUW_tyL ψ _ 8 _ κ hl hκ10, CC_tyL h7 _ 8 _ κ hl hκ10]
      have h2 := hR F hF D hD _ 0 hI _ (flB_sp hfl 8 hκ) i
      generalize tyL ψ 8 κ = κ' at h2 ⊢
      rw [S_cons, S_nil, Nat.one_mul, Nat.add_zero] at h2
      have e1 : Hv (Chess.R7.hF φ c K) = fun π i => φ (i / 8) * Hv (hC c K) π i := by funext π i; exact Hv_hF φ c K π i
      rw [e1, C.UU3_scale]
      have h3 : φ (i / 8) * CC (C.mrg B B') (fun t i => sg (i / 8) * dgT w V t (i / 8)) 8 0 κ' i ≤ 2 ^ lam * CC (C.mrg B B') (topG T) 8 0 κ' i := by
        rw [CC_scale (C.mrg B B') (dgT w V) sg, ← CC_smul (C.mrg B B') (topG T)]
        have := CC_scale (C.mrg B B') (dgT w V) (fun i => φ i * sg i) 8 0 κ' i
        rw [show φ (i / 8) * (sg (i / 8) * CC (C.mrg B B') (dgT w V) 8 0 κ' (i / 8)) = φ (i / 8) * sg (i / 8) * CC (C.mrg B B') (dgT w V) 8 0 κ' (i / 8) by
          rw [Nat.mul_assoc], ← this]
        exact CC_mono (fun t i => by rw [Nat.mul_assoc]; exact hT.le t i) 8 0 κ' i
      calc E * (φ (i / 8) * C.UU3 (Hv (hC c K)) 8 ⟨0, 0, 0, 0⟩ κ' i) = φ (i / 8) * (E * C.UU3 (Hv (hC c K)) 8 ⟨0, 0, 0, 0⟩ κ' i) := by ac_rfl
        _ ≤ φ (i / 8) * (E' * CC (C.mrg B B') (fun t i => sg (i / 8) * dgT w V t (i / 8)) 8 0 κ' i) := Nat.mul_le_mul_left _ h2
        _ = E' * (φ (i / 8) * CC (C.mrg B B') (fun t i => sg (i / 8) * dgT w V t (i / 8)) 8 0 κ' i) := by ac_rfl
        _ ≤ E' * (2 ^ lam * CC (C.mrg B B') (topG T) 8 0 κ' i) := Nat.mul_le_mul_left _ h3
        _ = _ := by rw [Nat.mul_assoc]) 0 i
  have h2 := S_mono (l := List.range 8) fun i _ => h1 i
  rw [S_mul_left, S_mul_left] at h2
  have h3 := Nat.le_trans h2 (Nat.mul_le_mul_left _ h)
  refine Nat.le_trans ?_ hX
  rw [Nat.le_div_iff_mul_le hE, Nat.mul_comm]
  exact h3

/-- The tables of a file serve all machines that agree with it on this file. -/
theorem T7.congr {n n' : Nat} {B B1 : Mch} {sb d m m' : Nat} {rows : P BR n} {StA : (P Nat 3 → Nat) → P (P Nat 3) n' → P (P Nat 4) n} {Z : ZT n}
    (h : T7 B sb d m m' rows StA Z) (e : B1 d = B d) : T7 B1 sb d m m' rows StA Z :=
  ⟨h.A, h.Z, fun t => by rw [e]; exact h.B t, h.R, h.s⟩

/-- `Eq7` from the tables, for files `d < 8`; behind them both machines have the table of file 7. -/
def eq7B {n n' : Nat} (r : P BR n) (r' : P BR n') : Bool :=
  Nat.beq n n' && (List.range (2 ^ n)).all fun t => (List.range 7).all fun τ => decide ((r.get t).2.getD τ [] = (r'.get t).2.getD τ [])

theorem eq7B_ok {n n' : Nat} {r : P BR n} {r' : P BR n'} (h : eq7B r r' = true) (t τ : Nat) (hτ : τ < 7) :
    (r'.get t).2.getD τ [] = (r.get t).2.getD τ [] := by
  unfold eq7B at h
  rw [Bool.and_eq_true] at h
  have hn := Nat.eq_of_beq_eq_true h.1
  subst hn
  have h1 := List.all_eq_true.1 (List.all_eq_true.1 h.2 (t % 2 ^ n) (List.mem_range.2 (Nat.mod_lt _ (Nat.two_pow_pos n)))) τ (List.mem_range.2 hτ)
  rw [get_mod, get_mod] at h1
  exact (of_decide_eq_true h1).symm

theorem Eq7.of {n0 n1 n2 n3 n4 n5 n6 n7 m0 m1 m2 m3 m4 m5 m6 m7 : Nat} {r0 : P BR n0} {r1 : P BR n1} {r2 : P BR n2} {r3 : P BR n3} {r4 : P BR n4}
    {r5 : P BR n5} {r6 : P BR n6} {r7 : P BR n7} {q0 : P BR m0} {q1 : P BR m1} {q2 : P BR m2} {q3 : P BR m3} {q4 : P BR m4} {q5 : P BR m5} {q6 : P BR m6} {q7 : P BR m7}
    (h0 : eq7B r0 q0 = true) (h1 : eq7B r1 q1 = true) (h2 : eq7B r2 q2 = true) (h3 : eq7B r3 q3 = true) (h4 : eq7B r4 q4 = true)
    (h5 : eq7B r5 q5 = true) (h6 : eq7B r6 q6 = true) (h7 : eq7B r7 q7 = true) :
    Eq7 (mkB r0 r1 r2 r3 r4 r5 r6 r7) (mkB q0 q1 q2 q3 q4 q5 q6 q7) := by
  intro d t τ hτ
  unfold mkB
  split
  · exact eq7B_ok h0 t τ hτ
  · exact eq7B_ok h1 t τ hτ
  · exact eq7B_ok h2 t τ hτ
  · exact eq7B_ok h3 t τ hτ
  · exact eq7B_ok h4 t τ hτ
  · exact eq7B_ok h5 t τ hτ
  · exact eq7B_ok h6 t τ hτ
  · exact eq7B_ok h7 t τ hτ

end Chess.R7.W
