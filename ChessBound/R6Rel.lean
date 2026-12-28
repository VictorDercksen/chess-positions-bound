import ChessBound.R6Cert
/-!
# From the certificate to the bound for a pair of kings
-/

namespace Chess.R6
open Count R5

/-! ## Exact pawn states as a machine -/

/-- The targets of a state for a type. -/
def selR (R : Row) (τ : Nat) : List (Nat × Nat) :=
  if τ < 7 then R.N.getD τ [] else if τ = 7 then (R.X.getD 0 []).getD 0 [] else if τ = 8 then (R.X.getD 0 []).getD 1 []
  else (R.X.getD 1 []).getD 0 []

theorem UU_dead {H : PS → Nat → Nat} (hH : ∀ π, π.dead → ∀ i, H π i = 0) (k : Nat) (π : PS) (h : π.dead) (κ : List Nat)
    (i : Nat) : UU H k π κ i = 0 := by
  induction k generalizing π κ with
  | zero => exact hH π h i
  | succ k ih =>
    refine S_eq_zero fun w _ => ih _ ?_ _
    simp only [PS.dead, act, actG] at *
    omega

theorem tw_len (τ : Nat) (hτ : τ < 10) (w : List Bool) (hw : w ∈ tw τ) : w.length = lenT τ := by
  have : (List.range 10).all (fun τ => (tw τ).all fun w => Nat.beq w.length (lenT τ)) = true := by decide +kernel
  exact Nat.eq_of_beq_eq_true (List.all_eq_true.1 (List.all_eq_true.1 this τ (List.mem_range.2 hτ)) w hw)

theorem grp_len (w : List Bool) : (grp w).w + (grp w).b = w.length := by
  show w.countP _ + w.countP _ = _
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [List.countP_cons, List.countP_cons, List.length_cons]
    cases b <;> simp at ih ⊢ <;> omega

/-- More than 16 pawns are impossible. -/
theorem UU_sum {H : PS → Nat → Nat} (hH : ∀ π, π.dead → ∀ i, H π i = 0) (k : Nat) (π : PS) (κ : List Nat)
    (hl : κ.length = k) (hκ : ∀ τ ∈ κ, τ < 10) (h : 16 < π.a + π.b + ln κ) (i : Nat) : UU H k π κ i = 0 := by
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
      have h2 := grp_len w
      have h3 : ln (τ :: κ) = lenT τ + ln κ := rfl
      show 16 < π.a + (grp w).w + (π.b + (grp w).b) + ln κ
      omega

/-- The sum over the words of a type, by the targets of a state. -/
theorem tw_le {d : Nat} {T : Tab} {π : PS} {R : Row} (h : chkR d T π R = true) (φ : PS → Nat) (ψ : Nat → Nat)
    (hd : ∀ ρ : PS, ρ.dead → φ ρ = 0) (hφ : ∀ ρ t, Ix T ρ t → φ ρ ≤ ψ t) (τ : Nat) :
    S (tw τ) (fun w => φ (act d π w)) ≤ S (selR R τ) fun z => z.1 * ψ z.2 := by
  simp only [chkR, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  have hN : ∀ a < 7, S (Wd a) (fun w => φ (act d π w)) ≤ S (R.N.getD a []) fun z => z.1 * ψ z.2 := fun a ha =>
    Nat.le_trans (Nat.le_of_eq (S_Wd a (by omega) fun g => φ (actG d π g))) (chkL_ok (h.1 a ha) φ ψ hd hφ)
  have hX : ∀ j t, j + t ≤ 1 → S (Wx j t) (fun w => φ (act d π w)) ≤ S ((R.X.getD j []).getD t []) fun z => z.1 * ψ z.2 :=
    fun j t ht => Nat.le_trans (Nat.le_of_eq (S_Wx j t (by omega) fun g => φ (actG d π g)))
      (chkL_ok (h.2 j (by omega) t (by omega)) φ ψ hd hφ)
  unfold tw selR
  split
  · exact hN τ (by assumption)
  · split
    · exact hX 0 0 (by omega)
    · split
      · exact hX 0 1 (by omega)
      · exact hX 1 0 (by omega)

/-- The machine `UB` with the values `top` at the end bounds the exact states. -/
def ULe (H : PS → Nat → Nat) (UB : Mch) (top : Nat → Nat → Nat) (k : Nat) (T : Tab) : Prop :=
  ∀ π t, Ix T π t → ∀ κ i, UU H k π κ i ≤ CC UB top k t κ i

theorem ULe.step {H : PS → Nat → Nat} (hH : ∀ π, π.dead → ∀ i, H π i = 0) {UB : Mch} {top : Nat → Nat → Nat}
    {k m n n' : Nat} {T T' : Tab} {rows : P Row n} {rr : P Nat n} {rr' : P Nat n'} (h : ULe H UB top k T')
    (hT : TabOK (7 - k) m T T' rows rr rr') (hB : ∀ t, UB (7 - k) t = selR (rows.get t)) : ULe H UB top (k + 1) T := by
  intro π t ht κ i
  simp only [UU, CC, hB]
  exact tw_le (hT.row ht).2 (fun ρ => UU H k ρ κ.tail i) (fun t => CC UB top k t κ.tail i)
    (fun ρ hρ => UU_dead hH k ρ hρ _ i) (fun ρ t h1 => h ρ t h1 κ.tail i) (κ.headD 0)

/-! ## The relation between states and functions -/

/-- Types that can occur on file `d` if `M`'s king stands on file `F`. -/
def spB (F d τ : Nat) : Bool := Nat.blt τ 7 || (Nat.blt τ 10 && (Nat.beq d (F + 1) || Nat.beq F (d + 1)))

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
  ∀ F < 8, ∀ π t, Ix T π t → ∀ κ, SpL F k κ → ∀ i,
    E * UU H k π κ i ≤ E' * S (A t) fun z => z.1 * CC B top k z.2 κ i

/-- Coefficient of function `j`. -/
def coef (l : List (Nat × Nat)) (j : Nat) : Nat := S l fun y => if Nat.beq y.2 j then y.1 else 0

theorem coef_sum (l : List (Nat × Nat)) (p : Nat) (X : Nat → Nat) :
    S (List.range p) (fun j => coef l j * X j) = S l fun y => if y.2 < p then y.1 * X y.2 else 0 := by
  unfold coef
  simp only [← S_mul_right]
  rw [S_comm]
  apply S_congr; intro y _
  have : ∀ j, (if Nat.beq y.2 j = true then y.1 else 0) * X j = if y.2 = j then y.1 * X j else 0 := by
    intro j
    by_cases h : y.2 = j
    · subst h; simp
    · have : Nat.beq y.2 j = false := Bool.eq_false_iff.2 fun e => h (Nat.eq_of_beq_eq_true e)
      simp [this, h]
  simp only [this]
  rw [S_ite_eq _ List.nodup_range y.2 fun j => y.1 * X j]
  simp only [List.mem_range]

def flatA (A : Nat → List (Nat × Nat)) (l : List (Nat × Nat)) : List (Nat × Nat) :=
  l.flatMap fun z => (A z.2).map fun y => (z.1 * y.1, y.2)

/-- `g` times `l` is at most `f` times `l'`, coefficient by coefficient. -/
def cmpL (p g f : Nat) (l l' : List (Nat × Nat)) : Bool :=
  l.all (fun y => Nat.blt y.2 p) && (List.range p).all fun j => Nat.ble (g * coef l j) (f * coef l' j)

theorem cmpL_ok {p g f : Nat} {l l' : List (Nat × Nat)} (h : cmpL p g f l l' = true) (X : Nat → Nat) :
    g * S l (fun y => y.1 * X y.2) ≤ f * S l' fun y => y.1 * X y.2 := by
  simp only [cmpL, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  have h1 : S l (fun y => y.1 * X y.2) = S l fun y => if y.2 < p then y.1 * X y.2 else 0 :=
    S_congr fun y hy => (ite_eq_left (show y.2 < p from Nat.le_of_ble_eq_true (h.1 y hy))).symm
  rw [h1, ← coef_sum]
  rw [← S_mul_left]
  have h2 : S (List.range p) (fun j => g * (coef l j * X j)) ≤ S (List.range p) fun j => f * (coef l' j * X j) :=
    S_mono fun j hj => by
      rw [← Nat.mul_assoc, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.le_of_ble_eq_true (h.2 j (List.mem_range.1 hj)))
  refine Nat.le_trans h2 ?_
  rw [S_mul_left, coef_sum]
  refine Nat.mul_le_mul_left _ (S_mono fun y _ => ?_)
  split
  · exact Nat.le_refl _
  · exact Nat.zero_le _

/-- One file with exact states: the functions before it are the states. -/
theorem Rel.step {H : PS → Nat → Nat} (hH : ∀ π, π.dead → ∀ i, H π i = 0) {B : Mch} {top : Nat → Nat → Nat}
    {k m n n' p g f E E' : Nat} {T T' : Tab} {rows : P Row n} {rr : P Nat n} {rr' : P Nat n'} {A : Nat → List (Nat × Nat)}
    (h : Rel H B top k T' A E E') (hT : TabOK (7 - k) m T T' rows rr rr')
    (hB : ∀ t < m, ∀ τ < 10, cmpL p g f (flatA A (selR (rows.get t) τ)) (B (7 - k) t τ) = true) :
    Rel H B top (k + 1) T (fun t => [(1, t)]) (g * E) (E' * f) := by
  intro F hF π t ht κ hκ i
  cases κ with
  | nil => exact hκ.elim
  | cons τ κ =>
    obtain ⟨h1, h2⟩ := hT.row ht
    simp only [UU, CC, List.headD_cons, List.tail_cons, S_cons, S_nil, Nat.one_mul, Nat.add_zero]
    have h3 := tw_le h2 (fun ρ => E * UU H k ρ κ i) (fun t => E' * S (A t) fun z => z.1 * CC B top k z.2 κ i)
      (fun ρ hρ => by simp only [UU_dead hH k ρ hρ, Nat.mul_zero]) (fun ρ t h4 => h F hF ρ t h4 κ hκ.2 i) τ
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

/-! ## Certificate -/

/-- The inequality for all lists of types `pre ++ κ`, `κ ∈ K`. -/
def Blk (UB B : Mch) (u v : Nat → Nat → Nat) (A : Nat → List (Nat × Nat)) (s sa k m : Nat) (pre : List Nat)
    (K : List (List Nat)) : Prop :=
  ∀ t < m, ∀ κ ∈ K, ∀ n < 31,
    2 ^ sa * LL 0 UB u k t (pre ++ κ) n ≤ S (A t) fun z => z.1 * LL s B v k z.2 (pre ++ κ) n

/-- Sizes of the combinations. -/
def AOK (A : Nat → List (Nat × Nat)) (sa m p : Nat) : Prop :=
  ∀ t < m, S (A t) (fun y => y.1) ≤ 2 ^ sa ∧ ∀ y ∈ A t, y.2 < p

theorem Blk.of {w k m p n n' q cK M s sa ua : Nat} {UB B : Mch} {u v : Nat → Nat → Nat} {A : Nat → List (Nat × Nat)}
    {N N' : Nat → Nat} (hw : 1 ≤ w) (hU : MAll UB 0 N k) (hu : ∀ t < N 0, ∀ n, u t n ≤ M) (hC : MAll B s N' k)
    (hv : ∀ t < N' 0, ∀ n, v t n ≤ M) (hm : N k = m) (hp : N' k = p) (hA : AOK A sa m p) (hua : ua ≤ sa) {VU : P Nat n} {VC : P Nat n'}
    {pre : List Nat} {K : List (List Nat)} (h1 : Pk w m VU (LL 0 UB u k) pre K) (h2 : Pk w p VC (LL s B v k) pre K)
    (hK : KB q cK K = true) (hq : preB (w - 1) M sa q cK k pre = true) {Hg : Nat}
    (hH : Dg w Hg fun i => if i < 31 * K.length then 2 ^ (w - 1) else 0)
    (h : ∀ t < m, Nat.beq (Nat.land (Nat.sub (Nat.add (sm VC (A t)) Hg) (Nat.mul (2 ^ ua) (VU.get t))) Hg) Hg = true) :
    Blk UB B u v A s ua k m pre K := by
  subst hm hp
  simp only [preB, Bool.and_eq_true, List.all_eq_true] at hq
  obtain ⟨⟨p1, p3⟩, p4⟩ := hq
  have p1 := Nat.eq_of_beq_eq_true p1
  have p4 : M * 2 ^ (ln pre + cK) * 2 ^ sa < 2 ^ (w - 1) := Nat.le_of_ble_eq_true p4
  have hww : 2 ^ (w - 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
  intro t ht κ hκ n hn
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hκ
  have bd : ∀ (s : Nat) (B : Mch) (v : Nat → Nat → Nat) (N : Nat → Nat), MAll B s N k → (∀ t < N 0, ∀ n, v t n ≤ M) →
      ∀ r < N k, ∀ j < K.length, ∀ n, LL s B v k r (pre ++ K.getD j []) n ≤ M * 2 ^ (ln pre + cK) := by
    intro s B v N hB hv r hr j hj n
    obtain ⟨k1, k2, k3⟩ := KB.at hK hj
    refine Nat.le_trans (LL_bd hB hv k (Nat.le_refl _) r hr _ (by rw [List.length_append, k1]; exact p1)
      (fun τ h => (List.mem_append.1 h).elim (fun h => Nat.le_of_ble_eq_true (p3 τ h)) (k2 τ)) n) ?_
    refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) ?_)
    rw [ln_append]; omega
  obtain ⟨a1, a2⟩ := hA t ht
  have g1 : ∀ i, S (A t) (fun y => y.1 * if i < 31 * K.length then LL s B v k y.2 (pre ++ K.getD (i / 31) []) (i % 31) else 0)
      < 2 ^ (w - 1) := by
    intro i
    by_cases hi : i < 31 * K.length
    · simp only [hi, ite_true]
      refine Nat.lt_of_le_of_lt ?_ p4
      refine Nat.le_trans (S_mono fun y hy => Nat.mul_le_mul_left _ (bd s B v N' hC hv y.2 (a2 y hy) _ (by omega) _)) ?_
      rw [S_mul_right, Nat.mul_comm]
      exact Nat.mul_le_mul_left _ a1
    · simp only [hi, ite_false, Nat.mul_zero, S_zero]; exact Nat.two_pow_pos _
  have g2 : ∀ i, 2 ^ ua * (if i < 31 * K.length then LL 0 UB u k t (pre ++ K.getD (i / 31) []) (i % 31) else 0) < 2 ^ (w - 1) := by
    intro i
    by_cases hi : i < 31 * K.length
    · simp only [hi, ite_true]
      refine Nat.lt_of_le_of_lt ?_ p4
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul (bd 0 UB u N hU hu t ht _ (by omega) _) (Nat.pow_le_pow_right (by decide) hua)
    · simp only [hi, ite_false, Nat.mul_zero]; exact Nat.two_pow_pos _
  have d1 := Dg.sm hw VC (fun r i => if i < 31 * K.length then LL s B v k r (pre ++ K.getD (i / 31) []) (i % 31) else 0) (A t) (fun y hy => h2 y.2 (a2 y hy)) fun i => Nat.lt_of_lt_of_le (g1 i) hww
  have d2 := (h1 t ht).mul' hw (2 ^ ua) fun i => Nat.lt_of_lt_of_le (g2 i) hww
  have := cmp_digits hw d2 d1 hH g2 g1 (fun i hi => by simp only [show ¬ i < 31 * K.length by omega, ite_false, Nat.mul_zero])
    (h t ht) (31 * j + n)
  have e1 : 31 * j + n < 31 * K.length := by omega
  have e2 : (31 * j + n) / 31 = j := by omega
  have e3 : (31 * j + n) % 31 = n := by omega
  have e4 : K.getD j [] = K[j] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
  simp only [e1, ite_true, e2, e3, e4] at this
  exact this

theorem CC_zero {B : Mch} {v : Nat → Nat → Nat} {n : Nat} (h : ∀ t, v t n = 0) (k t : Nat) (κ : List Nat) :
    CC B v k t κ n = 0 := by
  induction k generalizing t κ with
  | zero => exact h t
  | succ k ih => simp only [CC, ih, Nat.mul_zero]; exact S_zero _

/-- The certificate gives the relation. `sg n` is the unit of the packed values for `n` officers. -/
theorem Rel.of_blk {H : PS → Nat → Nat} (hH : ∀ π, π.dead → ∀ i, H π i = 0) {UB B : Mch} {u v : Nat → Nat → Nat}
    {A : Nat → List (Nat × Nat)} {s sa k m : Nat} {T : Tab} {sg : Nat → Nat}
    (hU : ULe H UB (fun t i => sg (i / 8) * u t (i / 8)) k T) (hm : ∀ π t, Ix T π t → t < m)
    (hu : ∀ t n, 31 ≤ n → u t n = 0)
    (h : ∀ F < 8, ∀ κ, SpL F k κ → ln κ ≤ 16 → ∃ pre K, Blk UB B u v A s sa k m pre K ∧ ∃ κ' ∈ K, κ = pre ++ κ') :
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
      calc 2 ^ (s * k) * 2 ^ sa * UU H k π (pre ++ κ') i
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
  · rw [UU_sum hH k π κ hκ.len.1 hκ.len.2 (by omega), Nat.mul_zero]; exact Nat.zero_le _

/-! ## The last step -/

theorem okT_file {F R df dr d τ : Nat} (h : okT (fileAt F R df dr d) τ) : spB F d τ = true := by
  simp only [spB, Bool.or_eq_true, Bool.and_eq_true]
  rcases h with h | ⟨h, h1⟩
  · exact .inl (Nat.ble_eq_true_of_le h)
  · refine .inr ⟨Nat.ble_eq_true_of_le h1, ?_⟩
    by_cases h2 : absd d F = 1
    · unfold absd at h2
      rcases (by omega : d = F + 1 ∨ F = d + 1) with e | e
      · left; rw [e]; exact Nat.beq_refl _
      · right; rw [e]; exact Nat.beq_refl _
    · exfalso
      have : plain (fileAt F R df dr d).2 = true := by
        unfold plain fileAt
        rw [List.all_eq_true]
        intro c hc
        simp only [List.mem_map] at hc
        obtain ⟨r, _, rfl⟩ := hc
        have h3 : ¬(absd d F = 1 ∧ r = R + 1 ∧ pawnRk r = true) := fun h => h2 h.1
        unfold cellAt
        simp only [h3, ite_false]
        repeat' split
        all_goals rfl
      rw [this] at h; cases h

theorem Adm.sp {F R df dr k : Nat} {κ : List Nat} (h : Adm (fileAt F R df dr) k κ) : SpL F k κ := by
  induction k generalizing κ with
  | zero => exact h
  | succ k ih =>
    cases κ with
    | nil => exact h.elim
    | cons τ κ => exact ⟨okT_file h.1, ih h.2⟩

/-- The value of one pair of kings from the evaluated machine. -/
theorem PairLE.of6 {B : Mch} {top : Nat → Nat → Nat} {T : Tab} {E E' : Nat}
    (hR : Rel (Hv hX) B top 8 T (fun t => [(1, t)]) E E') (hT : Nat.beq (look T ⟨0, 0, 0, 0⟩) 1 = true) {F R df dr e v c m : Nat}
    {rr V : P Nat 0} (h : VecF m rr V (HC B top (fileAt F R df dr) 8) e) (hm : Nat.blt 0 m = true) (hF : Nat.blt F 8 = true)
    (J u : Nat) (hJ : Nat.ble (J + u) 5 = true)
    (hf : ((List.range 8).all fun d => fileOK (fileAt F R df dr d).1 (fileAt F R df dr d).2 J u) = true)
    (hv : Nat.beq (dsum V) v = true)
    (hc : Nat.ble (E' * (e * v)) (E * (2 ^ 24 * (c * Ew F R df dr))) = true) (hE : Nat.blt 0 E = true) :
    PairLE F R df dr c := by
  have hI : Ix T ⟨0, 0, 0, 0⟩ 0 := ⟨by decide, by decide, by decide, by decide, Nat.eq_of_beq_eq_true hT⟩
  have hfl : FlOK (fileAt F R df dr) := fun d hd =>
    ⟨J, u, Nat.le_of_ble_eq_true hJ, List.all_eq_true.1 hf d (List.mem_range.2 hd)⟩
  have h1 : ∀ i, E * VF (Hv hX) (fileAt F R df dr) 8 ⟨0, 0, 0, 0⟩ i ≤ E' * HC B top (fileAt F R df dr) 8 0 i := fun i =>
    VF_le_HC hfl (fun κ hκ i => by
      have := hR F (Nat.le_of_ble_eq_true hF) _ 0 hI κ hκ.sp i
      simpa using this) i
  have h2 := S_mono (l := List.range 8) fun i _ => h1 i
  rw [S_mul_left, S_mul_left, VF_hX] at h2
  have h3 := Nat.le_trans h2 (Nat.mul_le_mul_left E' (h.fin hm hv))
  have h4 := Nat.le_trans h3 (Nat.le_of_ble_eq_true hc)
  exact Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_left h4 (Nat.le_of_ble_eq_true hE)) (Nat.two_pow_pos 24)

end Chess.R6
