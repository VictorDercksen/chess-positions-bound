import ChessBound.E7Cert
/-!
# One run for the seven patterns of an en passant target

Pattern `P`: the forced pawns stand on the files `P` and `P + 1`, on the even one a white pawn on rank 4 with empty squares behind it, on the odd one a black
pawn on rank 4.
-/

namespace Chess.R7.Ep
open Count R5 R6

/-- Forced contents of file `f` if it is one of the two files of the pattern. -/
def codeF (f r : Nat) : Nat := if r = 3 then 6 else if f % 2 = 0 ∧ (r = 1 ∨ r = 2) then 3 else 0
def codeE (P f r : Nat) : Nat := if f = P ∨ f = P + 1 then codeF f r else 0

/-- Rows of a pattern. -/
def rowsE (P : Nat) : List (List Nat) := (List.range 8).map fun f => (List.range 8).map (codeE P f)

/-- States: 0 the pattern is still to come, 1 its second file is the next one, 2 it has been seen (behind file `h` the only state has number 0). -/
def auE (d : Nat) : Au :=
  let z := (List.range 8).map fun _ => 0
  let c := (List.range 8).map (codeF d)
  match d with
  | 0 => ⟨[z, c], [[0, 1]], [some 0, some 1], []⟩
  | 6 => ⟨[c, c, z], [[0], [1], [2]], [some 1, some 2, some 2], []⟩
  | 7 => ⟨[c, z], [[], [0], [1]], [some 0, some 0], []⟩
  | _ => ⟨[z, c, c, z], [[0, 1], [2], [3]], [some 0, some 1, some 2, some 2], []⟩

theorem auE_ok : covB ((List.range 7).map fun P => (1, rowsE P)) (runs auE 8 0) = true := by decide +kernel

section
variable (F R df dr : Nat) (E : Nat → Nat → Nat) (W : Nat → Nat → Fl → Nat)

/-- The files of the automaton. -/
def fileA (f : Nat) : Fr := fileE F R df dr E W f (auE f)

theorem file1E_code (P : Nat) {f : Nat} (hf : f < 8) : file1E F R df dr E W (codeE P) f = fileCE F R df dr E W 8 (rowsE P) f := by
  unfold fileCE file1E
  have : ∀ r < 8, ((rowsE P).getD (f + 8 - 8) []).getD r 0 = codeE P f r := by
    intro r hr
    unfold rowsE
    rw [Nat.add_sub_cancel, getD_range_map _ _ hf, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hr]; rfl
  simp only [Fr.mk.injEq, true_and, and_true]
  apply List.map_congr_left; intro r hr
  rw [this r (List.mem_range.1 hr)]

theorem HC7_pats (B : Mch) (top : Nat → Nat → Nat) (i : Nat) :
    S (List.range 7) (fun P => HC7 B top (file1E F R df dr E W (codeE P)) 8 0 0 i) ≤ HC7 B top (fileA F R df dr E W) 8 0 0 i := by
  refine Nat.le_trans ?_ (HC7_runs F R df dr E W B top auE 8 (Nat.le_refl _) 0 0 i)
  refine Nat.le_trans (Nat.le_of_eq ?_) (covB_ok auE_ok fun c => HC7 B top (fileCE F R df dr E W 8 c) 8 0 0 i)
  rw [S_map]
  apply S_congr; intro P _
  dsimp only
  rw [Nat.one_mul, HC7_congr B top _ (fileCE F R df dr E W 8 (rowsE P)) 8 fun d hd => file1E_code F R df dr E W P (by omega)]
end

/-- Conditions on the files of all patterns. -/
def flB (fl : Nat → Nat → Fr) : Bool :=
  (List.range 7).all fun P => (List.range 8).all fun d => okF (fl P d) &&
    (!(fl P d).cs.any Cl.sp || ((Nat.beq d P || Nat.beq d (P + 1)) && (Nat.beq (d % 2) 1 || !lowB (fl P d).cs)))

theorem flB_sp {fl : Nat → Nat → Fr} (h : flB fl = true) {P : Nat} (hP : P < 7) (k : Nat) {κ : List Nat} (hk : Adm7 (fl P) k κ) : SpL P k κ := by
  induction k generalizing κ with
  | zero => exact hk
  | succ k ih =>
    cases κ with
    | nil => exact hk.elim
    | cons τ κ =>
      refine ⟨?_, ih hk.2⟩
      have h1 := List.all_eq_true.1 (List.all_eq_true.1 h P (List.mem_range.2 hP)) (7 - k) (List.mem_range.2 (by omega))
      rw [Bool.and_eq_true] at h1
      simp only [spB, Bool.or_eq_true, Bool.and_eq_true]
      rcases hk.1 with h2 | ⟨h3, h4, h5⟩
      · exact .inl (Nat.ble_eq_true_of_le h2)
      · have := h1.2
        rw [h3] at this
        simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at this
        refine .inr ⟨Nat.ble_eq_true_of_le h4, this.1, ?_⟩
        by_cases h9 : τ = 9
        · rcases this.2 with h6 | h6
          · exact .inr h6
          · rw [h5 h9] at h6; cases h6
        · exact .inl (Nat.ble_eq_true_of_le (by omega : τ + 1 ≤ 9))

/-- The exact value of the files of all patterns from the evaluated one. -/
theorem Mach7.run {c : Nat → Nat → Nat → Nat → Nat} {K : Nat} {sg φ : Nat → Nat} {w lam n : Nat} {V : P Nat n} {B : Mch} {E E' : Nat}
    (M : Mach7 c K sg w V B E E') {T : P (P Nat 5) n} (hT : topOK φ sg w lam V T) {F R df dr : Nat} {EE : Nat → Nat → Nat} {W : Nat → Nat → Fl → Nat}
    (hfl : flB (fun P => file1E F R df dr EE W (codeE P)) = true) {e v X : Nat}
    (h : S (List.range 8) (fun i => HC7 B (topG T) (fileA F R df dr EE W) 8 0 0 i) ≤ e * v) (hX : E' * 2 ^ lam * (e * v) / E ≤ X) :
    S (List.range 7) (fun P => S (List.range 8) fun s => VFE (Hv (hF φ c K)) (file1E F R df dr EE W (codeE P)) 8 ⟨0, 0, 0, 0⟩ 0 s) ≤ X := by
  obtain ⟨⟨T0, hR, hI⟩, hE⟩ := M
  have h1 : ∀ P < 7, ∀ i, E * VFE (Hv (hF φ c K)) (file1E F R df dr EE W (codeE P)) 8 ⟨0, 0, 0, 0⟩ 0 i ≤
      E' * 2 ^ lam * HC7 B (topG T) (file1E F R df dr EE W (codeE P)) 8 0 0 i := fun P hP i =>
    VFE_le_HC (fun d hd => by
      have := List.all_eq_true.1 (List.all_eq_true.1 hfl P (List.mem_range.2 hP)) d (List.mem_range.2 hd)
      rw [Bool.and_eq_true] at this; exact this.1) (fun κ hκ i => by
      have h2 := hR P hP _ 0 hI κ (flB_sp hfl hP 8 hκ) i
      rw [S_cons, S_nil, Nat.one_mul, Nat.add_zero] at h2
      have e1 : Hv (hF φ c K) = fun π i => φ (i / 8) * Hv (hC c K) π i := by funext π i; exact Hv_hF φ c K π i
      rw [e1, UUE_scale]
      have h3 : φ (i / 8) * CC B (fun t i => sg (i / 8) * dgT w V t (i / 8)) 8 0 κ i ≤ 2 ^ lam * CC B (topG T) 8 0 κ i := by
        rw [CC_scale B (dgT w V) sg, ← CC_smul B (topG T)]
        have := CC_scale B (dgT w V) (fun i => φ i * sg i) 8 0 κ i
        rw [show φ (i / 8) * (sg (i / 8) * CC B (dgT w V) 8 0 κ (i / 8)) = φ (i / 8) * sg (i / 8) * CC B (dgT w V) 8 0 κ (i / 8) by
          rw [Nat.mul_assoc], ← this]
        exact CC_mono (fun t i => by rw [Nat.mul_assoc]; exact hT.le t i) 8 0 κ i
      calc E * (φ (i / 8) * UUE (Hv (hC c K)) 8 ⟨0, 0, 0, 0⟩ κ i) = φ (i / 8) * (E * UUE (Hv (hC c K)) 8 ⟨0, 0, 0, 0⟩ κ i) := by ac_rfl
        _ ≤ φ (i / 8) * (E' * CC B (fun t i => sg (i / 8) * dgT w V t (i / 8)) 8 0 κ i) := Nat.mul_le_mul_left _ h2
        _ = E' * (φ (i / 8) * CC B (fun t i => sg (i / 8) * dgT w V t (i / 8)) 8 0 κ i) := by ac_rfl
        _ ≤ E' * (2 ^ lam * CC B (topG T) 8 0 κ i) := Nat.mul_le_mul_left _ h3
        _ = _ := by rw [Nat.mul_assoc]) 0 i
  have h2 : E * S (List.range 7) (fun P => S (List.range 8) fun s => VFE (Hv (hF φ c K)) (file1E F R df dr EE W (codeE P)) 8 ⟨0, 0, 0, 0⟩ 0 s) ≤
      E' * 2 ^ lam * (e * v) := by
    refine Nat.le_trans ?_ (Nat.mul_le_mul_left _ h)
    rw [← S_mul_left, ← S_mul_left]
    refine Nat.le_trans (S_mono fun P hP => ?_) (Nat.le_trans (Nat.le_of_eq (S_comm (List.range 7) (List.range 8) fun P s =>
      E' * 2 ^ lam * HC7 B (topG T) (file1E F R df dr EE W (codeE P)) 8 0 0 s)) (S_mono fun s _ => ?_))
    · rw [← S_mul_left]
      exact S_mono fun s _ => h1 P (List.mem_range.1 hP) s
    · rw [S_mul_left]
      exact Nat.mul_le_mul_left _ (HC7_pats F R df dr EE W B (topG T) s)
  refine Nat.le_trans ?_ hX
  rw [Nat.le_div_iff_mul_le hE, Nat.mul_comm]
  exact h2

end Chess.R7.Ep
