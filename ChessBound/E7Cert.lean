import ChessBound.E7Auto
import ChessBound.R7Link
/-!
# The certificate of a machine for the letters of `acE`

`R6Rel`, `R6Fin`, `R7LinkA` for lists of types with special types on two neighbouring files, black pawns on the odd files; same names, namespace
`Chess.R7.Ep`. The rows of the odd files contain the words with a black pawn (`TabE.odd`).
-/

namespace Chess.R7.Ep
open Count R5 R6

theorem fw_even {d : Nat} (h : d % 2 = 0) (w : List Bool) : fw d w = w := ite_eq_right (by omega)

/-! ## Tables of the exact states -/

/-- What the relations use of the rows of file `d`. -/
def TabE {n : Nat} (d m : Nat) (T T' : Tab) (rows : P Row n) : Prop := ∀ π t, Ix T π t → t < m ∧
  ∀ (φ : PS → Nat) (ψ : Nat → Nat), (∀ ρ : PS, ρ.dead → φ ρ = 0) → (∀ ρ t, Ix T' ρ t → φ ρ ≤ ψ t) →
    ∀ τ, S (tw τ) (fun w => φ (acE d π w)) ≤ S (selR (rows.get t) τ) fun z => z.1 * ψ z.2

/-- Even files: the letters are the colors. -/
theorem TabE.even {n n' d m : Nat} {T T' : Tab} {rows : P Row n} {rr : P Nat n} {rr' : P Nat n'} (h : TabOK d m T T' rows rr rr')
    (hd : Nat.beq (d % 2) 0 = true) : TabE d m T T' rows := fun π t ht => ⟨(h.row ht).1, fun φ ψ h1 h2 τ => by
  have := tw_le (h.row ht).2 φ ψ h1 h2 τ
  unfold acE
  simpa only [fw_even (Nat.eq_of_beq_eq_true hd)] using this⟩

/-- Groups of the words with one black pawn, with two pawns and the lower or the upper one black. -/
def GB : List (List (Nat × Gp)) := [[(1, ⟨1, 0, 1, 0⟩)], [(1, ⟨4, 1, 1, 0⟩), (1, ⟨3, 0, 2, 0⟩)], [(1, ⟨5, 1, 1, 1⟩), (1, ⟨3, 0, 2, 0⟩)]]
def tB (i : Nat) : List (List Bool) := match i with | 0 => Wx 0 0 | 1 => Wx 0 1 | _ => Wx 1 0

theorem GB_ok : (List.range 3).all (fun i => isGroups ((tB i).map fun w => grp (w.map (!·))) (GB.getD i [])) = true := by decide +kernel

theorem S_tB (i : Nat) (hi : i < 3) (F : Gp → Nat) : S (tB i) (fun w => F (grp (w.map (!·)))) = S (GB.getD i []) fun y => y.1 * F y.2 := by
  rw [← S_groups (List.all_eq_true.1 GB_ok i (List.mem_range.2 hi)), S_map]

/-- All words of a length are closed under the change of the colors. -/
theorem S_Wd_not (t : Nat) (f : List Bool → Nat) : S (Wd t) (fun w => f (w.map (!·))) = S (Wd t) f := by
  induction t generalizing f with
  | zero => rfl
  | succ t ih =>
    rw [Wd_ext t, Wd_ext t, ← ih fun w => f (w ++ [true]) + f (w ++ [false])]
    apply S_congr; intro w _
    rw [List.map_append, List.map_append]
    exact Nat.add_comm _ _

/-- The rows of a state on an odd file. -/
def chkRE (d : Nat) (T : Tab) (π : PS) (R : Row) : Bool :=
  ((List.range 7).all fun k => chkL d T π (GN.getD k []) (R.N.getD k [])) && (List.range 3).all fun i => chkL d T π (GB.getD i []) (selR R (7 + i))

theorem tw_leE {d : Nat} {T : Tab} {π : PS} {R : Row} (h : chkRE d T π R = true) (φ : PS → Nat) (ψ : Nat → Nat)
    (hd : ∀ ρ : PS, ρ.dead → φ ρ = 0) (hφ : ∀ ρ t, Ix T ρ t → φ ρ ≤ ψ t) (τ : Nat) :
    S (tw τ) (fun w => φ (act d π (w.map (!·)))) ≤ S (selR R τ) fun z => z.1 * ψ z.2 := by
  simp only [chkRE, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  by_cases hτ : τ < 7
  · have e1 : tw τ = Wd τ := by unfold tw; exact ite_eq_left hτ
    have e2 : selR R τ = R.N.getD τ [] := by unfold selR; exact ite_eq_left hτ
    rw [e1, e2, S_Wd_not τ fun w => φ (act d π w)]
    exact Nat.le_trans (Nat.le_of_eq (S_Wd τ (by omega) fun g => φ (actG d π g))) (chkL_ok (h.1 τ hτ) φ ψ hd hφ)
  · have key : ∀ i < 3, S (tB i) (fun w => φ (act d π (w.map (!·)))) ≤ S (selR R (7 + i)) fun z => z.1 * ψ z.2 := fun i hi =>
      Nat.le_trans (Nat.le_of_eq (S_tB i hi fun g => φ (actG d π g))) (chkL_ok (h.2 i hi) φ ψ hd hφ)
    by_cases h7 : τ = 7
    · subst h7; exact key 0 (by decide)
    · by_cases h8 : τ = 8
      · subst h8; exact key 1 (by decide)
      · have e1 : tw τ = tB 2 := by unfold tw; rw [ite_eq_right hτ, ite_eq_right h7, ite_eq_right h8]; rfl
        have e2 : selR R τ = selR R (7 + 2) := by
          show _ = selR R 9
          unfold selR; rw [ite_eq_right hτ, ite_eq_right h7, ite_eq_right h8]; rfl
        rw [e1, e2]; exact key 2 (by decide)

def chkQE {n : Nat} (d m : Nat) (T T' : Tab) (rows : P Row n) (q f : Nat) : Bool :=
  (List.range 81).all fun x =>
    match look T ⟨x % 9, x / 9, f, q⟩ with
    | 0 => true
    | t + 1 => Nat.blt t m && chkRE d T' ⟨x % 9, x / 9, f, q⟩ (rows.get t)

/-- Odd files. -/
theorem TabE.odd {n d m : Nat} {T T' : Tab} {rows : P Row n} (h : ∀ q < 64, ((List.range 9).all fun f => chkQE d m T T' rows q f) = true)
    (hd : Nat.beq (d % 2) 1 = true) : TabE d m T T' rows := by
  intro π t ht
  obtain ⟨h1, h2, h3, hq, h4⟩ := ht
  have h5 := List.all_eq_true.1 (List.all_eq_true.1 (h π.q hq) π.f (List.mem_range.2 (by omega))) (π.a + 9 * π.b) (List.mem_range.2 (by omega))
  have e : (⟨(π.a + 9 * π.b) % 9, (π.a + 9 * π.b) / 9, π.f, π.q⟩ : PS) = π := by
    cases π; simp only [PS.mk.injEq, and_true] at *; omega
  rw [e, h4] at h5
  simp only [Bool.and_eq_true] at h5
  refine ⟨by simpa using h5.1, fun φ ψ h6 h7 τ => ?_⟩
  have := tw_leE h5.2 φ ψ h6 h7 τ
  unfold acE fw
  simpa only [Nat.eq_of_beq_eq_true hd, ite_true] using this

theorem TabE.lt {n d m : Nat} {T T' : Tab} {rows : P Row n} (h : TabE d m T T' rows) (π : PS) (t : Nat) (ht : Ix T π t) : t < m := (h π t ht).1

theorem UUE_dead {H : PS → Nat → Nat} (hH : ∀ π, π.dead → ∀ i, H π i = 0) (k : Nat) (π : PS) (h : π.dead) (κ : List Nat)
    (i : Nat) : UUE H k π κ i = 0 := by
  induction k generalizing π κ with
  | zero => exact hH π h i
  | succ k ih =>
    refine S_eq_zero fun w _ => ih _ ?_ _
    simp only [PS.dead, acE, act, actG] at *
    omega

/-- More than 16 pawns are impossible. -/
theorem UUE_sum {H : PS → Nat → Nat} (hH : ∀ π, π.dead → ∀ i, H π i = 0) (k : Nat) (π : PS) (κ : List Nat)
    (hl : κ.length = k) (hκ : ∀ τ ∈ κ, τ < 10) (h : 16 < π.a + π.b + ln κ) (i : Nat) : UUE H k π κ i = 0 := by
  induction k generalizing π κ with
  | zero =>
    have : κ = [] := List.eq_nil_of_length_eq_zero hl
    subst this
    refine hH π ?_ i
    have : ln [] = 0 := rfl
    unfold PS.dead; omega
  | succ k ih =>
    cases κ with
    | nil => simp at hl
    | cons τ κ =>
      refine S_eq_zero fun w hw => ih _ κ (by simpa using hl) (fun τ h => hκ τ (List.mem_cons_of_mem _ h)) ?_
      have h1 := tw_len τ (hκ τ List.mem_cons_self) w hw
      have h2 := grp_len (fw (7 - k) w)
      have h4 : (fw (7 - k) w).length = w.length := by unfold fw; split <;> simp
      have h3 : ln (τ :: κ) = lenT τ + ln κ := rfl
      show 16 < π.a + (grp (fw (7 - k) w)).w + (π.b + (grp (fw (7 - k) w)).b) + ln κ
      omega

/-- The machine `UB` with the values `top` at the end bounds the exact states. -/
def ULe (H : PS → Nat → Nat) (UB : Mch) (top : Nat → Nat → Nat) (k : Nat) (T : Tab) : Prop :=
  ∀ π t, Ix T π t → ∀ κ i, UUE H k π κ i ≤ CC UB top k t κ i

theorem ULe.step {H : PS → Nat → Nat} (hH : ∀ π, π.dead → ∀ i, H π i = 0) {UB : Mch} {top : Nat → Nat → Nat}
    {k m n : Nat} {T T' : Tab} {rows : P Row n} (h : ULe H UB top k T')
    (hT : TabE (7 - k) m T T' rows) (hB : ∀ t, UB (7 - k) t = selR (rows.get t)) : ULe H UB top (k + 1) T := by
  intro π t ht κ i
  simp only [UUE, CC, hB]
  exact (hT π t ht).2 (fun ρ => UUE H k ρ κ.tail i) (fun t => CC UB top k t κ.tail i)
    (fun ρ hρ => UUE_dead hH k ρ hρ _ i) (fun ρ t h1 => h ρ t h1 κ.tail i) (κ.headD 0)

/-! ## The relation between states and functions -/

/-- Types that can occur on file `d` if the forced pawns stand on the files `F` and `F + 1`: the upper of two can be the forced one on an odd file only. -/
def spB (F d τ : Nat) : Bool := Nat.blt τ 7 || (Nat.blt τ 10 && ((Nat.beq d F || Nat.beq d (F + 1)) && (Nat.blt τ 9 || Nat.beq (d % 2) 1)))

def SpL (F : Nat) : Nat → List Nat → Prop
  | 0, κ => κ = []
  | _ + 1, [] => False
  | k + 1, τ :: κ => spB F (7 - k) τ = true ∧ SpL F k κ

theorem spB_lt {F d τ : Nat} (h : spB F d τ = true) : τ < 10 := by
  simp only [spB, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | h
  · have : τ < 7 := Nat.le_of_ble_eq_true h
    omega
  · exact Nat.le_of_ble_eq_true h.1

theorem SpL.len {F k : Nat} {κ : List Nat} (h : SpL F k κ) : κ.length = k ∧ ∀ τ ∈ κ, τ < 10 := by
  induction k generalizing κ with
  | zero => cases h; simp
  | succ k ih =>
    cases κ with
    | nil => exact h.elim
    | cons τ κ =>
      have := ih h.2
      refine ⟨by simp [this.1], fun x hx => ?_⟩
      cases hx with
      | head => exact spB_lt h.1
      | tail _ hx => exact this.2 x hx

/-- State number `t` is bounded by the combination `A t` of the functions. -/
def Rel (H : PS → Nat → Nat) (B : Mch) (top : Nat → Nat → Nat) (k : Nat) (T : Tab) (A : Nat → List (Nat × Nat))
    (E E' : Nat) : Prop :=
  ∀ F < 7, ∀ π t, Ix T π t → ∀ κ, SpL F k κ → ∀ i,
    E * UUE H k π κ i ≤ E' * S (A t) fun z => z.1 * CC B top k z.2 κ i

/-- One file with exact states: the functions before it are the states. -/
theorem Rel.step {H : PS → Nat → Nat} (hH : ∀ π, π.dead → ∀ i, H π i = 0) {B : Mch} {top : Nat → Nat → Nat}
    {k m n p g f E E' : Nat} {T T' : Tab} {rows : P Row n} {A : Nat → List (Nat × Nat)}
    (h : Rel H B top k T' A E E') (hT : TabE (7 - k) m T T' rows)
    (hB : ∀ t < m, ∀ τ < 10, cmpL p g f (flatA A (selR (rows.get t) τ)) (B (7 - k) t τ) = true) :
    Rel H B top (k + 1) T (fun t => [(1, t)]) (g * E) (E' * f) := by
  intro F hF π t ht κ hκ i
  cases κ with
  | nil => exact hκ.elim
  | cons τ κ =>
    obtain ⟨h1, h2⟩ := hT π t ht
    simp only [UUE, CC, List.headD_cons, List.tail_cons, S_cons, S_nil, Nat.one_mul, Nat.add_zero]
    have h3 := h2 (fun ρ => E * UUE H k ρ κ i) (fun t => E' * S (A t) fun z => z.1 * CC B top k z.2 κ i)
      (fun ρ hρ => by simp only [UUE_dead hH k ρ hρ, Nat.mul_zero]) (fun ρ t h4 => h F hF ρ t h4 κ hκ.2 i) τ
    rw [S_mul_left] at h3
    rw [Nat.mul_assoc]
    refine Nat.le_trans (Nat.mul_le_mul_left g h3) ?_
    have h5 := cmpL_ok (hB t h1 τ (spB_lt hκ.1)) fun r => CC B top k r κ i
    have h6 : S (flatA A (selR (rows.get t) τ)) (fun y => y.1 * CC B top k y.2 κ i) =
        S (selR (rows.get t) τ) fun z => z.1 * S (A z.2) fun y => y.1 * CC B top k y.2 κ i := by
      unfold flatA
      rw [S_flatMap]
      apply S_congr; intro z _
      rw [S_map, ← S_mul_left]
      apply S_congr; intro y _; exact Nat.mul_assoc _ _ _
    rw [h6] at h5
    calc g * S (selR (rows.get t) τ) (fun z => z.1 * (E' * S (A z.2) fun y => y.1 * CC B top k y.2 κ i))
        = E' * (g * S (selR (rows.get t) τ) fun z => z.1 * S (A z.2) fun y => y.1 * CC B top k y.2 κ i) := by
          rw [← S_mul_left, ← S_mul_left, ← S_mul_left]; apply S_congr; intro z _; ac_rfl
      _ ≤ E' * (f * S (B (7 - k) t τ) fun y => y.1 * CC B top k y.2 κ i) := Nat.mul_le_mul_left _ h5
      _ = _ := by rw [Nat.mul_assoc]

/-- The certificate gives the relation. `sg n` is the unit of the packed values for `n` officers. -/
theorem Rel.of_blk {H : PS → Nat → Nat} (hH : ∀ π, π.dead → ∀ i, H π i = 0) {UB B : Mch} {u v : Nat → Nat → Nat}
    {A : Nat → List (Nat × Nat)} {s sa k m : Nat} {T : Tab} {sg : Nat → Nat}
    (hU : ULe H UB (fun t i => sg (i / 8) * u t (i / 8)) k T) (hm : ∀ π t, Ix T π t → t < m)
    (hu : ∀ t n, 31 ≤ n → u t n = 0)
    (h : ∀ F < 7, ∀ κ, SpL F k κ → ln κ ≤ 16 → ∃ pre K, Blk UB B u v A s sa k m pre K ∧ ∃ κ' ∈ K, κ = pre ++ κ') :
    Rel H B (fun t i => sg (i / 8) * v t (i / 8)) k T A (2 ^ (s * k) * 2 ^ sa) 1 := by
  intro F hF π t ht κ hκ i
  rw [Nat.one_mul]
  by_cases h1 : ln κ ≤ 16
  · by_cases hn : i / 8 < 31
    · obtain ⟨pre, K, h2, κ', h3, rfl⟩ := h F hF κ hκ h1
      have h4 := h2 t (hm π t ht) κ' h3 (i / 8) hn
      rw [LL_zero] at h4
      have h5 := hU π t ht (pre ++ κ') i
      rw [CC_scale] at h5
      simp only [CC_scale]
      calc 2 ^ (s * k) * 2 ^ sa * UUE H k π (pre ++ κ') i
          ≤ 2 ^ (s * k) * 2 ^ sa * (sg (i / 8) * CC UB u k t (pre ++ κ') (i / 8)) := Nat.mul_le_mul_left _ h5
        _ = 2 ^ (s * k) * sg (i / 8) * (2 ^ sa * CC UB u k t (pre ++ κ') (i / 8)) := by ac_rfl
        _ ≤ 2 ^ (s * k) * sg (i / 8) * S (A t) fun z => z.1 * LL s B v k z.2 (pre ++ κ') (i / 8) :=
            Nat.mul_le_mul_left _ h4
        _ = S (A t) fun z => z.1 * (sg (i / 8) * (2 ^ (s * k) * LL s B v k z.2 (pre ++ κ') (i / 8))) := by
            rw [← S_mul_left]; apply S_congr; intro z _; ac_rfl
        _ ≤ _ := S_mono fun z _ => Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (LL_le s B v k z.2 _ _))
    · have h5 := hU π t ht κ i
      rw [CC_scale, CC_zero (fun t => hu t _ (by omega)), Nat.mul_zero] at h5
      rw [Nat.le_zero.1 h5, Nat.mul_zero]; exact Nat.zero_le _
  · rw [UUE_sum hH k π κ hκ.len.1 hκ.len.2 (by omega), Nat.mul_zero]; exact Nat.zero_le _

/-! ## Lists of types -/

/-- Types of the files 6 and 7, sorted by the number of pawns: class 0 without special types, class 1 with a special type on
file 6, class 2 on file 7, class 3 on both. -/
def KS (cl : Nat) : List (List Nat) :=
  let A := List.range 7; let X := [7, 8]; let Y := [7, 8, 9]
  let l := match cl with
    | 0 => A.flatMap fun a => A.map fun b => [a, b]
    | 1 => X.flatMap fun a => A.map fun b => [a, b]
    | 2 => A.flatMap fun a => Y.map fun b => [a, b]
    | _ => X.flatMap fun a => Y.map fun b => [a, b]
  (List.range 13).flatMap fun s => l.filter fun κ => Nat.beq (ln κ) s

/-- Those with at most `c` pawns. -/
def Kc (cl c : Nat) : List (List Nat) := (KS cl).filter fun κ => Nat.ble (ln κ) c

/-- Class `cl` is possible for the pattern `F`. -/
def clB4 (F cl : Nat) : Bool := match cl with | 0 => true | 1 => spB F 6 7 | 2 => spB F 7 7 | _ => spB F 6 7 && spB F 7 7

theorem Kc_pre : ∀ cl < 4, ∀ c < 17, ∀ c' ≤ c, Kc cl c' <+: Kc cl c := by
  have : ((List.range 4).all fun cl => (List.range 17).all fun c => (List.range (c + 1)).all fun c' =>
      (Kc cl c').isPrefixOf (Kc cl c)) = true := by decide +kernel
  intro cl h1 c h2 c' h3
  exact List.isPrefixOf_iff_prefix.1 (List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 this cl
    (List.mem_range.2 h1)) c (List.mem_range.2 h2)) c' (List.mem_range.2 (by omega)))

/-- Types of the files 2 to 5 that can occur together with class `cl`. -/
def admB (cl a b c d : Nat) : Bool :=
  (List.range 7).any fun F => spB F 2 a && spB F 3 b && spB F 4 c && spB F 5 d &&
    clB4 F cl

theorem cover {F : Nat} (hF : F < 7) {κ : List Nat} (h : SpL F 6 κ) :
    ∃ cl < 4, ∃ a b c d, a < 10 ∧ b < 10 ∧ c < 10 ∧ d < 10 ∧ admB cl a b c d = true ∧
      ∃ κ' ∈ Kc cl (ln κ'), κ = [a, b, c, d] ++ κ' := by
  match κ, h with
  | [a, b, c, d, e, f], ⟨h2, h3, h4, h5, h6, h7, _⟩ =>
    have key : ((List.range 7).all fun F => (List.range 10).all fun e => (List.range 10).all fun f =>
        !(spB F 6 e && spB F 7 f) || ((List.range 4).any fun cl => decide ([e, f] ∈ Kc cl (ln [e, f])) &&
          clB4 F cl)) = true := by decide +kernel
    have h8 := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 key F (List.mem_range.2 hF)) e
      (List.mem_range.2 (spB_lt h6))) f (List.mem_range.2 (spB_lt h7))
    have h6 : spB F 6 e = true := h6
    have h7 : spB F 7 f = true := h7
    rw [h6, h7] at h8
    simp only [Bool.and_self, Bool.not_true, Bool.false_or, List.any_eq_true, List.mem_range, Bool.and_eq_true,
      decide_eq_true_eq] at h8
    obtain ⟨cl, c1, c2, c3⟩ := h8
    refine ⟨cl, c1, a, b, c, d, spB_lt h2, spB_lt h3, spB_lt h4, spB_lt h5, ?_, [e, f], c2, rfl⟩
    unfold admB
    rw [List.any_eq_true]
    refine ⟨F, List.mem_range.2 hF, ?_⟩
    have h2 : spB F 2 a = true := h2
    have h3 : spB F 3 b = true := h3
    have h4 : spB F 4 c = true := h4
    have h5 : spB F 5 d = true := h5
    rw [h2, h3, h4, h5, c3]; rfl

/-- The blocks for all types of the files 2 to 5 give the hypothesis of `Rel.of_blk`. -/
theorem blk_all {UB B : Mch} {u v : Nat → Nat → Nat} {A : Nat → List (Nat × Nat)} {s sa m : Nat}
    (h : ∀ cl < 4, ∀ d < 10, ∀ c < 10, ∀ b < 10, ∀ a < 10, admB cl a b c d = true → ln [a, b, c, d] ≤ 16 →
      Blk UB B u v A s sa 6 m [a, b, c, d] (Kc cl (16 - ln [a, b, c, d]))) :
    ∀ F < 7, ∀ κ, SpL F 6 κ → ln κ ≤ 16 → ∃ pre K, Blk UB B u v A s sa 6 m pre K ∧ ∃ κ' ∈ K, κ = pre ++ κ' := by
  intro F hF κ hκ hl
  obtain ⟨cl, h1, a, b, c, d, ha, hb, hc, hd, h2, κ', h3, rfl⟩ := cover hF hκ
  rw [ln_append] at hl
  refine ⟨_, _, h cl h1 d hd c hc b hb a ha h2 (by omega), κ', ?_, rfl⟩
  unfold Kc at h3 ⊢
  rw [List.mem_filter] at h3 ⊢
  exact ⟨h3.1, Nat.ble_eq_true_of_le (by omega)⟩

theorem lt4 {p : Nat → Prop} (h0 : p 0) (h1 : p 1) (h2 : p 2) (h3 : p 3) : ∀ t < 4, p t := by
  intro t ht
  rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3) with rfl | rfl | rfl | rfl <;> assumption

/-- Restriction to a shorter list. -/
theorem Pk.cutQ {w m n : Nat} {V : P Nat n} {f : Nat → List Nat → Nat → Nat} {pre : List Nat} {cl c c' cK N mk : Nat}
    (h : Pk w m V f pre (Kc cl c)) (hF : KF 2 (Kc cl c') cK N) (hmk : mk = 2 ^ (w * (31 * N)) - 1)
    (hc : (Nat.blt cl 4 && Nat.blt c 17 && Nat.ble c' c) = true) :
    Pk w m (mapQ Nat Nat (fun x => Nat.land x mk) n V) f pre (Kc cl c') := by
  simp only [Bool.and_eq_true] at hc
  refine h.cut (Kc_pre cl (Nat.le_of_ble_eq_true hc.1.1) c (Nat.le_of_ble_eq_true hc.1.2) c' (Nat.le_of_ble_eq_true hc.2))
    fun t _ => ?_
  rw [mapQ_get, hF.l, hmk]

/-- Blocks whose types can not occur, or with too many pawns. -/
theorem vac {cl a b c d : Nat} {p : Prop} (h : (admB cl a b c d && Nat.ble (ln [a, b, c, d]) 16) = false) :
    admB cl a b c d = true → ln [a, b, c, d] ≤ 16 → p := by
  intro h1 h2
  rw [h1, Nat.ble_eq_true_of_le h2] at h; cases h

theorem vac10 {cl b c d : Nat} {p : Nat → Prop}
    (h : ((List.range 10).all fun a => !(admB cl a b c d && Nat.ble (ln [a, b, c, d]) 16)) = true) :
    ∀ a < 10, admB cl a b c d = true → ln [a, b, c, d] ≤ 16 → p a := fun a ha =>
  vac (Bool.not_eq_true'  _ |>.mp (List.all_eq_true.1 h a (List.mem_range.2 ha)))

theorem toBlk {p : Prop} {x : Bool} {y z : Nat} (h : p) : x = true → y ≤ z → p := fun _ _ => h

/-! ## The machine -/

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

/-- One machine: its certificate for the constants `c`. `N`: size of the table of the values at the end. -/
structure Mach7 (c : Nat → Nat → Nat → Nat → Nat) (K : Nat) (sg : Nat → Nat) (w : Nat) {n : Nat} (V : P Nat n) (B : Mch) (E E' : Nat) : Prop where
  rel : ∃ T, Rel (Hv (hC c K)) B (fun t i => sg (i / 8) * dgT w V t (i / 8)) 8 T (fun t => [(1, t)]) E E' ∧ Ix T ⟨0, 0, 0, 0⟩ 0
  pos : 0 < E

theorem Mach7.of {c : Nat → Nat → Nat → Nat → Nat} {K : Nat} {sg : Nat → Nat} {w n : Nat} {V : P Nat n} {B : Mch} {E E' : Nat} {T : Tab}
    (h : Rel (Hv (hC c K)) B (fun t i => sg (i / 8) * dgT w V t (i / 8)) 8 T (fun t => [(1, t)]) E E')
    (hT : Nat.beq (look T ⟨0, 0, 0, 0⟩) 1 = true) (hE : Nat.blt 0 E = true) : Mach7 c K sg w V B E E' :=
  ⟨⟨T, h, by decide, by decide, by decide, by decide, Nat.eq_of_beq_eq_true hT⟩, Nat.le_of_ble_eq_true hE⟩

/-- `Rel.step'` for any constants. -/
theorem Rel.step7 {h : Nat → Nat → Nat → Nat → Nat} {B : Mch} {top : Nat → Nat → Nat} {k k' d m n p g f E E' : Nat} {T T' : Tab}
    {rows : P Row n} {A : Nat → List (Nat × Nat)} (hR : Rel (Hv h) B top k T' A E E')
    (hd : Nat.beq d (7 - k) = true) (hk : Nat.beq k' (k + 1) = true) (hT : TabE d m T T' rows)
    (hB : ∀ t < m, ((List.range 10).all fun τ => cmpL p g f (flatA A (selR (rows.get t) τ)) (B d t τ)) = true) :
    Rel (Hv h) B top k' T (fun t => [(1, t)]) (g * E) (E' * f) := by
  cases Nat.eq_of_beq_eq_true hd
  cases Nat.eq_of_beq_eq_true hk
  exact hR.step (Hv_dead h) hT fun t ht τ hτ => List.all_eq_true.1 (hB t ht) τ (List.mem_range.2 hτ)

theorem UUE_scale (H : PS → Nat → Nat) (φ : Nat → Nat) (k : Nat) (π : PS) (κ : List Nat) (i : Nat) :
    UUE (fun π i => φ (i / 8) * H π i) k π κ i = φ (i / 8) * UUE H k π κ i := by
  induction k generalizing π κ with
  | zero => rfl
  | succ k ih =>
    simp only [UUE, ih]
    exact S_mul_left _ _ _

end Chess.R7.Ep
