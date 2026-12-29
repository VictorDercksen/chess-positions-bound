import ChessBound.E7Cert
/-!
# The certificate of a machine for 13 types of files

`R6Cert`, `R6Rel`, `R6Fin`, `E7Cert` for lists of types with marks of both colors: type 10 is one black pawn, 11 and 12 are two pawns with the lower or
the upper one black. A white mark (types 7 to 9) stands next to a file `F`, a black mark next to a file `D`. The rows of the exact states for the types
10 to 12 are those of the changed colors (`Ep.chkRE`), for all files. Same names, namespace `Chess.R7.W.C`.
-/

namespace Chess.R7.W.C
open Count R5 R6

/-! ## Types -/

/-- Number of pawns of a type. -/
def len3 (τ : Nat) : Nat := if τ < 10 then lenT τ else lenT (τ - 3)
/-- Words of a type. -/
def tw3 (τ : Nat) : List (List Bool) := if τ < 10 then tw τ else (tw (τ - 3)).map fun w => w.map (!·)
/-- Rows of a type: `r` for the colors as they are, `r'` for the changed ones. -/
def sel3 {n n' : Nat} (r : P Row n) (r' : P Row n') (t τ : Nat) : List (Nat × Nat) :=
  if τ < 10 then selR (r.get t) τ else selR (r'.get t) (τ - 3)

theorem tw3_len (τ : Nat) (hτ : τ < 13) (w : List Bool) (hw : w ∈ tw3 τ) : w.length = len3 τ := by
  unfold tw3 at hw; unfold len3
  split at hw
  · rename_i h; rw [ite_eq_left h]; exact tw_len τ h w hw
  · rename_i h; rw [ite_eq_right h]
    obtain ⟨v, h1, rfl⟩ := List.mem_map.1 hw
    rw [List.length_map]; exact tw_len _ (by omega) v h1

/-! ## Sizes, packed values -/

/-- Sizes of a table of a machine with `m` functions before file `d` and `m'` after it. -/
def MOK (B : Mch) (s d m m' : Nat) : Prop :=
  ∀ t < m, ∀ τ < 13, S (B d t τ) (fun y => y.1) ≤ 2 ^ (len3 τ + s) ∧ ∀ y ∈ B d t τ, y.2 < m'

def ln (κ : List Nat) : Nat := S κ len3

/-- All sizes: `N k` functions for the last `k` files. -/
def MAll (B : Mch) (s : Nat) (N : Nat → Nat) (kmax : Nat) : Prop := ∀ k < kmax, MOK B s (7 - k) (N (k + 1)) (N k)

theorem LL_bd {s : Nat} {B : Mch} {v : Nat → Nat → Nat} {N : Nat → Nat} {kmax M : Nat} (hB : MAll B s N kmax)
    (hv : ∀ t < N 0, ∀ n, v t n ≤ M) (k : Nat) (hk : k ≤ kmax) (t : Nat) (ht : t < N k) (κ : List Nat) (hl : κ.length = k)
    (hκ : ∀ τ ∈ κ, τ < 13) (n : Nat) : LL s B v k t κ n ≤ M * 2 ^ ln κ := by
  induction k generalizing t κ with
  | zero =>
    refine Nat.le_trans (hv t ht n) (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
  | succ k ih =>
    cases κ with
    | nil => simp at hl
    | cons τ κ =>
      obtain ⟨h1, h2⟩ := hB k hk t ht τ (hκ τ List.mem_cons_self)
      simp only [LL, List.headD_cons, List.tail_cons]
      apply Nat.div_le_of_le_mul
      have h3 : S (B (7 - k) t τ) (fun z => z.1 * LL s B v k z.2 κ n) ≤
          S (B (7 - k) t τ) fun z => z.1 * (M * 2 ^ ln κ) := S_mono fun z hz =>
        Nat.mul_le_mul_left _ (ih (by omega) z.2 (h2 z hz) κ (by simpa using hl)
          fun τ h => hκ τ (List.mem_cons_of_mem _ h))
      refine Nat.le_trans h3 ?_
      rw [S_mul_right]
      refine Nat.le_trans (Nat.mul_le_mul_right _ h1) (Nat.le_of_eq ?_)
      show _ = 2 ^ s * (M * 2 ^ (len3 τ + S κ len3))
      rw [Nat.pow_add, Nat.pow_add]
      show _ * (M * 2 ^ S κ len3) = _
      ac_rfl

/-- Lists of `q` types with at most `cK` pawns. -/
def KB (q cK : Nat) (K : List (List Nat)) : Bool :=
  K.all fun κ => Nat.beq κ.length q && κ.all (fun τ => Nat.blt τ 13) && Nat.ble (ln κ) cK

theorem KB.at {q cK : Nat} {K : List (List Nat)} (h : KB q cK K = true) {j : Nat} (hj : j < K.length) :
    (K.getD j []).length = q ∧ (∀ τ ∈ K.getD j [], τ < 13) ∧ ln (K.getD j []) ≤ cK := by
  have hm : K.getD j [] ∈ K := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; exact List.getElem_mem hj
  have := List.all_eq_true.1 h _ hm
  simp only [Bool.and_eq_true, List.all_eq_true] at this
  exact ⟨Nat.eq_of_beq_eq_true this.1.1, fun τ hτ => Nat.le_of_ble_eq_true (this.1.2 τ hτ), Nat.le_of_ble_eq_true this.2⟩

/-- The types before `K`, and the size of the digits. -/
def preB (w M s q cK k : Nat) (pre : List Nat) : Bool :=
  Nat.beq (pre.length + q) k && pre.all (fun τ => Nat.blt τ 13) && Nat.blt (M * 2 ^ (ln pre + cK) * 2 ^ s) (2 ^ w)

theorem ln_append (a b : List Nat) : ln (a ++ b) = ln a + ln b := S_append _ _ _

/-- One more file, type `τ`, before the division. -/
theorem Pk.up0 {w k m m' n' q cK M s : Nat} (hw : 1 ≤ w) {V : P Nat n'} {B : Mch} {v : Nat → Nat → Nat} {N : Nat → Nat}
    {kmax : Nat} (hB : MAll B s N kmax) (hv : ∀ t < N 0, ∀ n, v t n ≤ M) (hk : k < kmax) (hm : N (k + 1) = m)
    (hm' : N k = m') {pre : List Nat} {K : List (List Nat)} (h : Pk w m' V (LL s B v k) pre K) {τ : Nat}
    (hK : KB q cK K = true) (hp : preB w M s q cK (k + 1) (τ :: pre) = true) (t : Nat) (ht : t < m) :
    Dg w (sm V (B (7 - k) t τ)) fun i => if i < 31 * K.length then
      S (B (7 - k) t τ) (fun z => z.1 * LL s B v k z.2 (pre ++ K.getD (i / 31) []) (i % 31)) else 0 := by
  subst hm hm'
  simp only [preB, List.all_cons, Bool.and_eq_true, List.all_eq_true] at hp
  obtain ⟨⟨p1, p2, p3⟩, p4⟩ := hp
  have p1 := Nat.eq_of_beq_eq_true p1
  have hτ : τ < 13 := Nat.le_of_ble_eq_true p2
  have p4 : M * 2 ^ (ln (τ :: pre) + cK) * 2 ^ s < 2 ^ w := Nat.le_of_ble_eq_true p4
  obtain ⟨h1, h2⟩ := hB k hk t ht τ hτ
  have h3 := Dg.sm hw V (fun r i => if i < 31 * K.length then LL s B v k r (pre ++ K.getD (i / 31) []) (i % 31) else 0)
    (B (7 - k) t τ) (fun y hy => h y.2 (h2 y hy)) (fun i => ?_)
  · refine h3.congr fun i => ?_
    by_cases hi : i < 31 * K.length
    · simp only [hi, ite_true]
    · simp only [hi, ite_false, Nat.mul_zero]; exact S_zero _
  · by_cases hi : i < 31 * K.length
    · simp only [hi, ite_true]
      obtain ⟨k1, k2, k3⟩ := KB.at hK (j := i / 31) (by omega)
      have h4 : S (B (7 - k) t τ) (fun y => y.1 * LL s B v k y.2 (pre ++ K.getD (i / 31) []) (i % 31)) ≤
          S (B (7 - k) t τ) fun y => y.1 * (M * 2 ^ ln (pre ++ K.getD (i / 31) [])) := S_mono fun y hy =>
        Nat.mul_le_mul_left _ (LL_bd hB hv k (by omega) y.2 (h2 y hy) _
          (by rw [List.length_append, k1]; simp only [List.length_cons] at p1; omega)
          (fun τ' h => (List.mem_append.1 h).elim (fun h => Nat.le_of_ble_eq_true (p3 τ' h)) (k2 τ')) _)
      rw [S_mul_right] at h4
      refine Nat.lt_of_le_of_lt (Nat.le_trans h4 (Nat.mul_le_mul_right _ h1)) ?_
      refine Nat.lt_of_le_of_lt ?_ p4
      rw [show 2 ^ (len3 τ + s) * (M * 2 ^ ln (pre ++ K.getD (i / 31) [])) =
        M * 2 ^ (len3 τ + ln (pre ++ K.getD (i / 31) [])) * 2 ^ s by rw [Nat.pow_add, Nat.pow_add]; ac_rfl]
      refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) ?_))
      rw [ln_append]
      show _ ≤ len3 τ + ln pre + cK
      omega
    · simp only [hi, ite_false, Nat.mul_zero, S_zero]; exact Nat.two_pow_pos _

/-- One more file, exact values. -/
theorem Pk.up {w k m m' n n' q cK M : Nat} (hw : 1 ≤ w) {V : P Nat n'} {B : Mch} {v : Nat → Nat → Nat} {N : Nat → Nat}
    {kmax : Nat} (hB : MAll B 0 N kmax) (hv : ∀ t < N 0, ∀ n, v t n ≤ M) (hk : k < kmax) (hm : N (k + 1) = m)
    (hm' : N k = m') {pre : List Nat} {K : List (List Nat)} (h : Pk w m' V (LL 0 B v k) pre K) {τ : Nat}
    (hK : KB q cK K = true) (hp : preB w M 0 q cK (k + 1) (τ :: pre) = true) {V' : P Nat n}
    (hV : ∀ t < m, V'.get t = sm V (B (7 - k) t τ)) : Pk w m V' (LL 0 B v (k + 1)) (τ :: pre) K := by
  intro t ht
  rw [hV t ht]
  refine (Pk.up0 hw hB hv hk hm hm' h hK hp t ht).congr fun i => ?_
  split
  · simp only [LL, Nat.pow_zero, Nat.div_one]; rfl
  · rfl

/-- One more file, divided by `2 ^ s`. -/
theorem Pk.dn {w k m m' n n' q cK M s L msk : Nat} (hw : 1 ≤ w) (hs : s ≤ w) {V : P Nat n'} {B : Mch}
    {v : Nat → Nat → Nat} {N : Nat → Nat}
    {kmax : Nat} (hB : MAll B s N kmax) (hv : ∀ t < N 0, ∀ n, v t n ≤ M) (hk : k < kmax) (hm : N (k + 1) = m)
    (hm' : N k = m') {pre : List Nat} {K : List (List Nat)} (h : Pk w m' V (LL s B v k) pre K) {τ : Nat}
    (hK : KB q cK K = true) (hp : preB w M s q cK (k + 1) (τ :: pre) = true) {V' : P Nat n}
    (hmsk : Dg w msk fun i => if i < L then 2 ^ (w - s) - 1 else 0) (hL : Nat.ble (31 * K.length) L = true)
    (hV : ∀ t < m, V'.get t = Nat.land (Nat.shiftRight (sm V (B (7 - k) t τ)) s) msk) :
    Pk w m V' (LL s B v (k + 1)) (τ :: pre) K := by
  have hL := Nat.le_of_ble_eq_true hL
  intro t ht
  rw [hV t ht]
  refine ((Pk.up0 hw hB hv hk hm hm' h hK hp t ht).sdiv hs hmsk).congr fun i => ?_
  by_cases hi : i < 31 * K.length
  · rw [ite_eq_left (by omega : i < L)]; simp only [hi, ite_true]; rfl
  · simp only [hi, ite_false, Nat.zero_div, ite_self]

theorem Blk.of {w k m p n n' q cK M s sa ua : Nat} {UB B : Mch} {u v : Nat → Nat → Nat} {A : Nat → List (Nat × Nat)}
    {N N' : Nat → Nat} (hw : 1 ≤ w) (hU : MAll UB 0 N k) (hu : ∀ t < N 0, ∀ n, u t n ≤ M) (hC : MAll B s N' k)
    (hv : ∀ t < N' 0, ∀ n, v t n ≤ M) (hm : N k = m) (hp : N' k = p) (hA : R6.AOK A sa m p) (hua : ua ≤ sa) {VU : P Nat n} {VC : P Nat n'}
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

/-! ## Tables of the exact states -/

/-- What the relations use of the rows of file `d`. -/
def TabW {n n' : Nat} (d m : Nat) (T T' : Tab) (rows : P Row n) (rows' : P Row n') : Prop := ∀ π t, Ix T π t → t < m ∧
  ∀ (φ : PS → Nat) (ψ : Nat → Nat), (∀ ρ : PS, ρ.dead → φ ρ = 0) → (∀ ρ t, Ix T' ρ t → φ ρ ≤ ψ t) →
    ∀ τ, S (tw3 τ) (fun w => φ (act d π w)) ≤ S (sel3 rows rows' t τ) fun z => z.1 * ψ z.2

theorem TabW.of {n n' m' d m m2 : Nat} {T T' : Tab} {rows : P Row n} {rows' : P Row m'} {rr : P Nat n} {rr' : P Nat n'}
    (h : TabOK d m T T' rows rr rr') (h' : ∀ q < 64, ((List.range 9).all fun f => Ep.chkQE d m2 T T' rows' q f) = true) :
    TabW d m T T' rows rows' := by
  intro π t ht
  refine ⟨(h.row ht).1, fun φ ψ h6 h7 τ => ?_⟩
  unfold tw3 sel3
  split
  · exact tw_le (h.row ht).2 φ ψ h6 h7 τ
  · obtain ⟨h1, h2, h3, hq, h4⟩ := ht
    have h5 := List.all_eq_true.1 (List.all_eq_true.1 (h' π.q hq) π.f (List.mem_range.2 (by omega))) (π.a + 9 * π.b) (List.mem_range.2 (by omega))
    have e : (⟨(π.a + 9 * π.b) % 9, (π.a + 9 * π.b) / 9, π.f, π.q⟩ : PS) = π := by
      cases π; simp only [PS.mk.injEq, and_true] at *; omega
    rw [e, h4] at h5
    simp only [Bool.and_eq_true] at h5
    rw [S_map]
    exact Ep.tw_leE h5.2 φ ψ h6 h7 (τ - 3)

theorem TabW.lt {n n' d m : Nat} {T T' : Tab} {rows : P Row n} {rows' : P Row n'} (h : TabW d m T T' rows rows') (π : PS) (t : Nat)
    (ht : Ix T π t) : t < m := (h π t ht).1

/-- Exact states for a list of types. -/
def UU3 (H : PS → Nat → Nat) : Nat → PS → List Nat → Nat → Nat
  | 0, π, _, i => H π i
  | k + 1, π, κ, i => S (tw3 (κ.headD 0)) fun w => UU3 H k (act (7 - k) π w) κ.tail i

theorem UU3_dead {H : PS → Nat → Nat} (hH : ∀ π, π.dead → ∀ i, H π i = 0) (k : Nat) (π : PS) (h : π.dead) (κ : List Nat)
    (i : Nat) : UU3 H k π κ i = 0 := by
  induction k generalizing π κ with
  | zero => exact hH π h i
  | succ k ih =>
    refine S_eq_zero fun w _ => ih _ ?_ _
    simp only [PS.dead, act, actG] at *
    omega

/-- More than 16 pawns are impossible. -/
theorem UU3_sum {H : PS → Nat → Nat} (hH : ∀ π, π.dead → ∀ i, H π i = 0) (k : Nat) (π : PS) (κ : List Nat)
    (hl : κ.length = k) (hκ : ∀ τ ∈ κ, τ < 13) (h : 16 < π.a + π.b + ln κ) (i : Nat) : UU3 H k π κ i = 0 := by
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
      have h1 := tw3_len τ (hκ τ List.mem_cons_self) w hw
      have h2 := grp_len w
      have h3 : ln (τ :: κ) = len3 τ + ln κ := rfl
      show 16 < π.a + (grp w).w + (π.b + (grp w).b) + ln κ
      omega

theorem UU3_scale (H : PS → Nat → Nat) (φ : Nat → Nat) (k : Nat) (π : PS) (κ : List Nat) (i : Nat) :
    UU3 (fun π i => φ (i / 8) * H π i) k π κ i = φ (i / 8) * UU3 H k π κ i := by
  induction k generalizing π κ with
  | zero => rfl
  | succ k ih =>
    simp only [UU3, ih]
    exact S_mul_left _ _ _

/-- The machine `UB` with the values `top` at the end bounds the exact states. -/
def ULe (H : PS → Nat → Nat) (UB : Mch) (top : Nat → Nat → Nat) (k : Nat) (T : Tab) : Prop :=
  ∀ π t, Ix T π t → ∀ κ i, UU3 H k π κ i ≤ CC UB top k t κ i

theorem ULe.step {H : PS → Nat → Nat} (hH : ∀ π, π.dead → ∀ i, H π i = 0) {UB : Mch} {top : Nat → Nat → Nat}
    {k m n n' : Nat} {T T' : Tab} {rows : P Row n} {rows' : P Row n'} (h : ULe H UB top k T')
    (hT : TabW (7 - k) m T T' rows rows') (hB : ∀ t, UB (7 - k) t = sel3 rows rows' t) : ULe H UB top (k + 1) T := by
  intro π t ht κ i
  simp only [UU3, CC, hB]
  exact (hT π t ht).2 (fun ρ => UU3 H k ρ κ.tail i) (fun t => CC UB top k t κ.tail i)
    (fun ρ hρ => UU3_dead hH k ρ hρ _ i) (fun ρ t h1 => h ρ t h1 κ.tail i) (κ.headD 0)

/-! ## The relation between states and functions -/

/-- A white mark on file `d` stands next to `F`. -/
def okW (F d τ : Nat) : Bool := Nat.blt τ 7 || Nat.ble 10 τ || Nat.beq (d + 1) F || Nat.beq d (F + 1)
/-- A black mark on file `d` stands next to `D`. -/
def okK (D d τ : Nat) : Bool := Nat.blt τ 10 || Nat.beq (d + 1) D || Nat.beq d (D + 1)
/-- Types that can occur on file `d`. -/
def spB (F D d τ : Nat) : Bool := Nat.blt τ 13 && okW F d τ && okK D d τ

def SpL (F D : Nat) : Nat → List Nat → Prop
  | 0, κ => κ = []
  | _ + 1, [] => False
  | k + 1, τ :: κ => spB F D (7 - k) τ = true ∧ SpL F D k κ

theorem spB_lt {F D d τ : Nat} (h : spB F D d τ = true) : τ < 13 := by
  simp only [spB, Bool.and_eq_true] at h
  exact Nat.le_of_ble_eq_true h.1.1

theorem SpL.len {F D k : Nat} {κ : List Nat} (h : SpL F D k κ) : κ.length = k ∧ ∀ τ ∈ κ, τ < 13 := by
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
  ∀ F < 8, ∀ D < 8, ∀ π t, Ix T π t → ∀ κ, SpL F D k κ → ∀ i,
    E * UU3 H k π κ i ≤ E' * S (A t) fun z => z.1 * CC B top k z.2 κ i

/-- One file with exact states: the functions before it are the states. -/
theorem Rel.step {H : PS → Nat → Nat} (hH : ∀ π, π.dead → ∀ i, H π i = 0) {B : Mch} {top : Nat → Nat → Nat}
    {k m n n' p g f E E' : Nat} {T T' : Tab} {rows : P Row n} {rows' : P Row n'} {A : Nat → List (Nat × Nat)}
    (h : Rel H B top k T' A E E') (hT : TabW (7 - k) m T T' rows rows')
    (hB : ∀ t < m, ∀ τ < 13, cmpL p g f (flatA A (sel3 rows rows' t τ)) (B (7 - k) t τ) = true) :
    Rel H B top (k + 1) T (fun t => [(1, t)]) (g * E) (E' * f) := by
  intro F hF D hD π t ht κ hκ i
  cases κ with
  | nil => exact hκ.elim
  | cons τ κ =>
    obtain ⟨h1, h2⟩ := hT π t ht
    simp only [UU3, CC, List.headD_cons, List.tail_cons, S_cons, S_nil, Nat.one_mul, Nat.add_zero]
    have h3 := h2 (fun ρ => E * UU3 H k ρ κ i) (fun t => E' * S (A t) fun z => z.1 * CC B top k z.2 κ i)
      (fun ρ hρ => by simp only [UU3_dead hH k ρ hρ, Nat.mul_zero]) (fun ρ t h4 => h F hF D hD ρ t h4 κ hκ.2 i) τ
    rw [S_mul_left] at h3
    rw [Nat.mul_assoc]
    refine Nat.le_trans (Nat.mul_le_mul_left g h3) ?_
    have h5 := cmpL_ok (hB t h1 τ (spB_lt hκ.1)) fun r => CC B top k r κ i
    have h6 : S (flatA A (sel3 rows rows' t τ)) (fun y => y.1 * CC B top k y.2 κ i) =
        S (sel3 rows rows' t τ) fun z => z.1 * S (A z.2) fun y => y.1 * CC B top k y.2 κ i := by
      unfold flatA
      rw [S_flatMap]
      apply S_congr; intro z _
      rw [S_map, ← S_mul_left]
      apply S_congr; intro y _; exact Nat.mul_assoc _ _ _
    rw [h6] at h5
    calc g * S (sel3 rows rows' t τ) (fun z => z.1 * (E' * S (A z.2) fun y => y.1 * CC B top k y.2 κ i))
        = E' * (g * S (sel3 rows rows' t τ) fun z => z.1 * S (A z.2) fun y => y.1 * CC B top k y.2 κ i) := by
          rw [← S_mul_left, ← S_mul_left, ← S_mul_left]; apply S_congr; intro z _; ac_rfl
      _ ≤ E' * (f * S (B (7 - k) t τ) fun y => y.1 * CC B top k y.2 κ i) := Nat.mul_le_mul_left _ h5
      _ = _ := by rw [Nat.mul_assoc]

/-- The certificate gives the relation. `sg n` is the unit of the packed values for `n` officers. -/
theorem Rel.of_blk {H : PS → Nat → Nat} (hH : ∀ π, π.dead → ∀ i, H π i = 0) {UB B : Mch} {u v : Nat → Nat → Nat}
    {A : Nat → List (Nat × Nat)} {s sa k m : Nat} {T : Tab} {sg : Nat → Nat}
    (hU : ULe H UB (fun t i => sg (i / 8) * u t (i / 8)) k T) (hm : ∀ π t, Ix T π t → t < m)
    (hu : ∀ t n, 31 ≤ n → u t n = 0)
    (h : ∀ F < 8, ∀ D < 8, ∀ κ, SpL F D k κ → ln κ ≤ 16 → ∃ pre K, Blk UB B u v A s sa k m pre K ∧ ∃ κ' ∈ K, κ = pre ++ κ') :
    Rel H B (fun t i => sg (i / 8) * v t (i / 8)) k T A (2 ^ (s * k) * 2 ^ sa) 1 := by
  intro F hF D hD π t ht κ hκ i
  rw [Nat.one_mul]
  by_cases h1 : ln κ ≤ 16
  · by_cases hn : i / 8 < 31
    · obtain ⟨pre, K, h2, κ', h3, rfl⟩ := h F hF D hD κ hκ h1
      have h4 := h2 t (hm π t ht) κ' h3 (i / 8) hn
      rw [LL_zero] at h4
      have h5 := hU π t ht (pre ++ κ') i
      rw [CC_scale] at h5
      simp only [CC_scale]
      calc 2 ^ (s * k) * 2 ^ sa * UU3 H k π (pre ++ κ') i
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
  · rw [UU3_sum hH k π κ hκ.len.1 hκ.len.2 (by omega), Nat.mul_zero]; exact Nat.zero_le _

/-! ## Lists of types -/

/-- Marks on the files 6 and 7 for the classes 0 to 6: 0 none, 1 white, 2 black. -/
def cl6 (cl : Nat) : Nat := match cl with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 1 | 4 => 1 | 5 => 2 | _ => 2
def cl7 (cl : Nat) : Nat := match cl with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 0 | 4 => 2 | 5 => 0 | _ => 1
/-- Types with a mark. -/
def kd (k : Nat) : List Nat := match k with | 0 => List.range 7 | 1 => [7, 8, 9] | _ => [10, 11, 12]
/-- One type with this mark. -/
def rp (k : Nat) : Nat := match k with | 0 => 0 | 1 => 7 | _ => 10

/-- Types of the files 6 and 7, sorted by the number of pawns. -/
def KS (cl : Nat) : List (List Nat) :=
  let l := (kd (cl6 cl)).flatMap fun a => (kd (cl7 cl)).map fun b => [a, b]
  (List.range 13).flatMap fun s => l.filter fun κ => Nat.beq (ln κ) s

theorem MAll.of {B : Mch} {s : Nat} {N : Nat → Nat} (h0 : MOK B s 7 (N 1) (N 0)) (h1 : MOK B s 6 (N 2) (N 1))
    (h2 : MOK B s 5 (N 3) (N 2)) (h3 : MOK B s 4 (N 4) (N 3)) (h4 : MOK B s 3 (N 5) (N 4)) (h5 : MOK B s 2 (N 6) (N 5)) :
    MAll B s N 6 := by
  intro k hk
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

/-- Those with at most `c` pawns. -/
def Kc (cl c : Nat) : List (List Nat) := (KS cl).filter fun κ => Nat.ble (ln κ) c

/-- What the steps need to know about a list `K`. -/
structure KF (q : Nat) (K : List (List Nat)) (cK N : Nat) : Prop where
  b : KB q cK K = true
  l : K.length = N
  h : Nat.ble N 49 = true

theorem Kc_pre : ∀ cl < 7, ∀ c < 17, ∀ c' ≤ c, Kc cl c' <+: Kc cl c := by
  have : ((List.range 7).all fun cl => (List.range 17).all fun c => (List.range (c + 1)).all fun c' =>
      (Kc cl c').isPrefixOf (Kc cl c)) = true := by decide +kernel
  intro cl h1 c h2 c' h3
  exact List.isPrefixOf_iff_prefix.1 (List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 this cl
    (List.mem_range.2 h1)) c (List.mem_range.2 h2)) c' (List.mem_range.2 (by omega)))

/-- Types of the files 2 to 5 that can occur together with class `cl`. -/
def admB (cl a b c d : Nat) : Bool :=
  ((List.range 8).any fun F => okW F 2 a && okW F 3 b && okW F 4 c && okW F 5 d && okW F 6 (rp (cl6 cl)) && okW F 7 (rp (cl7 cl))) &&
  (List.range 8).any fun D => okK D 2 a && okK D 3 b && okK D 4 c && okK D 5 d && okK D 6 (rp (cl6 cl)) && okK D 7 (rp (cl7 cl))

theorem cover {F D : Nat} (hF : F < 8) (hD : D < 8) {κ : List Nat} (h : SpL F D 6 κ) :
    ∃ cl < 7, ∃ a b c d, a < 13 ∧ b < 13 ∧ c < 13 ∧ d < 13 ∧ admB cl a b c d = true ∧
      ∃ κ' ∈ Kc cl (ln κ'), κ = [a, b, c, d] ++ κ' := by
  match κ, h with
  | [a, b, c, d, e, f], ⟨h2, h3, h4, h5, h6, h7, _⟩ =>
    have k1 : ((List.range 13).all fun e => (List.range 13).all fun f => (List.range 7).all fun cl =>
        !((kd (cl6 cl)).contains e && (kd (cl7 cl)).contains f) || decide ([e, f] ∈ Kc cl (ln [e, f]))) = true := by decide +kernel
    have k2 : ((List.range 8).all fun F => (List.range 8).all fun D => (List.range 13).all fun e => (List.range 13).all fun f =>
        !(spB F D 6 e && spB F D 7 f) || ((List.range 7).any fun cl => ((kd (cl6 cl)).contains e && (kd (cl7 cl)).contains f) &&
          (okW F 6 (rp (cl6 cl)) && okW F 7 (rp (cl7 cl)) && okK D 6 (rp (cl6 cl)) && okK D 7 (rp (cl7 cl))))) = true := by decide +kernel
    have h8 := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 k2 F (List.mem_range.2 hF)) D (List.mem_range.2 hD)) e
      (List.mem_range.2 (spB_lt h6))) f (List.mem_range.2 (spB_lt h7))
    have e6 : spB F D 6 e = true := h6
    have e7 : spB F D 7 f = true := h7
    rw [e6, e7] at h8
    simp only [Bool.and_self, Bool.not_true, Bool.false_or, List.any_eq_true, List.mem_range] at h8
    obtain ⟨cl, c1, c2⟩ := h8
    rw [Bool.and_eq_true] at c2
    have h9 := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 k1 e (List.mem_range.2 (spB_lt h6))) f (List.mem_range.2 (spB_lt h7))) cl
      (List.mem_range.2 c1)
    rw [c2.1] at h9
    simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq] at h9
    refine ⟨cl, c1, a, b, c, d, spB_lt h2, spB_lt h3, spB_lt h4, spB_lt h5, ?_, [e, f], h9, rfl⟩
    have h2 : spB F D 2 a = true := h2
    have h3 : spB F D 3 b = true := h3
    have h4 : spB F D 4 c = true := h4
    have h5 : spB F D 5 d = true := h5
    have c3 := c2.2
    simp only [spB, Bool.and_eq_true] at h2 h3 h4 h5 c3
    unfold admB
    rw [Bool.and_eq_true, List.any_eq_true, List.any_eq_true]
    refine ⟨⟨F, List.mem_range.2 hF, ?_⟩, ⟨D, List.mem_range.2 hD, ?_⟩⟩
    · rw [h2.1.2, h3.1.2, h4.1.2, h5.1.2, c3.1.1.1, c3.1.1.2]; rfl
    · rw [h2.2, h3.2, h4.2, h5.2, c3.1.2, c3.2]; rfl

/-- The blocks for all types of the files 2 to 5 give the hypothesis of `Rel.of_blk`. -/
theorem blk_all {UB B : Mch} {u v : Nat → Nat → Nat} {A : Nat → List (Nat × Nat)} {s sa m : Nat}
    (h : ∀ cl < 7, ∀ d < 13, ∀ c < 13, ∀ b < 13, ∀ a < 13, admB cl a b c d = true → ln [a, b, c, d] ≤ 16 →
      Blk UB B u v A s sa 6 m [a, b, c, d] (Kc cl (16 - ln [a, b, c, d]))) :
    ∀ F < 8, ∀ D < 8, ∀ κ, SpL F D 6 κ → ln κ ≤ 16 → ∃ pre K, Blk UB B u v A s sa 6 m pre K ∧ ∃ κ' ∈ K, κ = pre ++ κ' := by
  intro F hF D hD κ hκ hl
  obtain ⟨cl, h1, a, b, c, d, ha, hb, hc, hd, h2, κ', h3, rfl⟩ := cover hF hD hκ
  rw [ln_append] at hl
  refine ⟨_, _, h cl h1 d hd c hc b hb a ha h2 (by omega), κ', ?_, rfl⟩
  unfold Kc at h3 ⊢
  rw [List.mem_filter] at h3 ⊢
  exact ⟨h3.1, Nat.ble_eq_true_of_le (by omega)⟩

theorem lt7 {p : Nat → Prop} (h0 : p 0) (h1 : p 1) (h2 : p 2) (h3 : p 3) (h4 : p 4) (h5 : p 5) (h6 : p 6) : ∀ t < 7, p t := by
  intro t ht
  rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6) with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem lt13 {p : Nat → Prop} (h0 : p 0) (h1 : p 1) (h2 : p 2) (h3 : p 3) (h4 : p 4) (h5 : p 5) (h6 : p 6) (h7 : p 7)
    (h8 : p 8) (h9 : p 9) (h10 : p 10) (h11 : p 11) (h12 : p 12) : ∀ t < 13, p t := by
  intro t ht
  rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

/-! ## Steps with written out tables -/

/-- Machine of the exact states. -/
def mkU {n2 n3 n4 n5 n6 n7 m2 m3 m4 m5 m6 m7 : Nat} (r2 : P Row n2) (r3 : P Row n3) (r4 : P Row n4) (r5 : P Row n5) (r6 : P Row n6) (r7 : P Row n7)
    (q2 : P Row m2) (q3 : P Row m3) (q4 : P Row m4) (q5 : P Row m5) (q6 : P Row m6) (q7 : P Row m7) : Mch := fun d t =>
  match d with
    | 0 => sel3 r2 q2 t | 1 => sel3 r2 q2 t | 2 => sel3 r2 q2 t | 3 => sel3 r3 q3 t | 4 => sel3 r4 q4 t | 5 => sel3 r5 q5 t | 6 => sel3 r6 q6 t
    | _ => sel3 r7 q7 t

/-- `St` is one step of the exact machine. -/
def UStep (w M : Nat) (UB : Mch) (u : Nat → Nat → Nat) (k m m' : Nat) {n n' : Nat} (τ : Nat) (St : P Nat n' → P Nat n) : Prop :=
  ∀ (V : P Nat n') (pre : List Nat) (K : List (List Nat)) (q cK N : Nat), KF q K cK N → Pk w m' V (LL 0 UB u k) pre K →
    preB w M 0 q cK (k + 1) (τ :: pre) = true → Pk w m (St V) (LL 0 UB u (k + 1)) (τ :: pre) K

/-- `St` is one step of the compressed machine, rounded down. -/
def LStep (w M s : Nat) (B : Mch) (v : Nat → Nat → Nat) (k m m' : Nat) {n n' : Nat} (τ : Nat) (St : P Nat n' → P Nat n) : Prop :=
  ∀ (V : P Nat n') (pre : List Nat) (K : List (List Nat)) (q cK N : Nat), KF q K cK N → Pk w m' V (LL s B v k) pre K →
    preB w M s q cK (k + 1) (τ :: pre) = true → Pk w m (St V) (LL s B v (k + 1)) (τ :: pre) K

theorem LStep.of {w M s k m m' n n' τ msk : Nat} (hw : Nat.ble 1 w = true) (hs : Nat.ble s w = true) {B : Mch}
    {N : Nat → Nat} (hB : MAll B s N 6)
    {v : Nat → Nat → Nat} (hv : ∀ t < N 0, ∀ n, v t n ≤ M) (hk : Nat.blt k 6 = true) (hm : N (k + 1) = m) (hm' : N k = m')
    (hmsk : Dg w msk fun i => if i < 1519 then 2 ^ (w - s) - 1 else 0)
    {St : P Nat n' → P Nat n} {rows : P BR n} {f : P Nat n' → BR → Nat}
    (hf : ∀ V R, f V R = Nat.land (Nat.shiftRight (sm V (R.2.getD τ [])) s) msk)
    (hR : ∀ t, B (7 - k) t τ = (rows.get t).2.getD τ []) (hS : ∀ V, St V = P.map (f V) rows) : LStep w M s B v k m m' τ St := by
  intro V pre K q cK _ hK h hp
  have hL : Nat.ble (31 * K.length) 1519 = true := by
    have := Nat.le_of_ble_eq_true hK.h
    rw [hK.l]; exact Nat.ble_eq_true_of_le (by omega)
  refine Pk.dn (Nat.le_of_ble_eq_true hw) (Nat.le_of_ble_eq_true hs) hB hv (Nat.le_of_ble_eq_true hk) hm hm' h hK.b hp hmsk hL
    fun t _ => ?_
  rw [hS, P.get_map, hf, hR]

theorem Blk.ofQ {w m p n n' cK M s sa ua N : Nat} {UB B : Mch} {u v : Nat → Nat → Nat} {At : P (List (Nat × Nat)) n}
    {Nu Nv : Nat → Nat} (hw : Nat.ble 1 w = true) (hU : MAll UB 0 Nu 6) (hu : ∀ t < Nu 0, ∀ n, u t n ≤ M)
    (hC : MAll B s Nv 6) (hv : ∀ t < Nv 0, ∀ n, v t n ≤ M) (hm : Nu 6 = m) (hp : Nv 6 = p)
    (hA : R6.AOK (fun t => At.get t) sa m p) (hua : Nat.ble ua sa = true) {Ck : P Nat n' → Nat → P Nat n → P Bool n} (hCk : CmpOK ua At Ck)
    {VU : P Nat n} {VC : P Nat n'}
    {pre : List Nat} {K : List (List Nat)} (hK : KF 2 K cK N) (h1 : Pk w m VU (LL 0 UB u 6) pre K)
    (h2 : Pk w p VC (LL s B v 6) pre K) (hq : preB (w - 1) M sa 2 cK 6 pre = true) {Hg : Nat}
    (hH : Dg w Hg fun i => if i < 31 * N then 2 ^ (w - 1) else 0) (h : andQ n (Ck VC Hg VU) = true) :
    Blk UB B u v (fun t => At.get t) s ua 6 m pre K := by
  refine Blk.of (Nat.le_of_ble_eq_true hw) hU hu hC hv hm hp hA (Nat.le_of_ble_eq_true hua) h1 h2 hK.b hq (by rw [hK.l]; exact hH) fun t _ => ?_
  have h3 := andQ_get _ h t
  rw [hCk, map2Q_get] at h3
  rw [← smQ_eq]
  exact h3

/-- `τ'` is the number of the type in the rows that are used. -/
theorem UStep.of {w M k m m' n n' τ τ' : Nat} (hw : Nat.ble 1 w = true) {UB : Mch} {N : Nat → Nat} (hB : MAll UB 0 N 6)
    {u : Nat → Nat → Nat} (hv : ∀ t < N 0, ∀ n, u t n ≤ M) (hk : Nat.blt k 6 = true) (hm : N (k + 1) = m) (hm' : N k = m')
    {St : P Nat n' → P Nat n} {rows : P Row n} {f : P Nat n' → Row → Nat} (hf : ∀ V R, f V R = sm V (selR R τ'))
    (hR : ∀ t, UB (7 - k) t τ = selR (rows.get t) τ') (hS : ∀ V, St V = P.map (f V) rows) : UStep w M UB u k m m' τ St := by
  intro V pre K q cK _ hK h hp
  refine Pk.up (Nat.le_of_ble_eq_true hw) hB hv (Nat.le_of_ble_eq_true hk) hm hm' h hK.b hp fun t _ => ?_
  rw [hS, P.get_map, hf, hR]

/-- Restriction to a shorter list. -/
theorem Pk.cutQ {w m n : Nat} {V : P Nat n} {f : Nat → List Nat → Nat → Nat} {pre : List Nat} {cl c c' cK N mk : Nat}
    (h : Pk w m V f pre (Kc cl c)) (hF : KF 2 (Kc cl c') cK N) (hmk : mk = 2 ^ (w * (31 * N)) - 1)
    (hc : (Nat.blt cl 7 && Nat.blt c 17 && Nat.ble c' c) = true) :
    Pk w m (mapQ Nat Nat (fun x => Nat.land x mk) n V) f pre (Kc cl c') := by
  simp only [Bool.and_eq_true] at hc
  refine R6.Pk.cut h (Kc_pre cl (Nat.le_of_ble_eq_true hc.1.1) c (Nat.le_of_ble_eq_true hc.1.2) c' (Nat.le_of_ble_eq_true hc.2))
    fun t _ => ?_
  rw [mapQ_get, hF.l, hmk]

/-- Sizes of a row of the machine, for the 13 types. -/
noncomputable def szQ13 (s m : Nat) (f : Nat → List (Nat × Nat)) : Bool :=
  (List.range 13).all fun τ => szQ (Nat.pow 2 (Nat.add (len3 τ) s)) m (f τ) 0

theorem MOK.ofL {B : Mch} {s d m m' n : Nat} {rows : P BR n} (hf : ∀ t τ, B d t τ = (rows.get t).2.getD τ [])
    (h : ∀ t < m, szQ13 s m' (ntQ _ (gtQ BR n rows t).2) = true) : MOK B s d m m' := by
  intro t ht τ hτ
  have h1 := h t ht
  rw [gtQ_eq] at h1
  have := szQ_ok (List.all_eq_true.1 h1 τ (List.mem_range.2 hτ))
  rw [Nat.zero_add, ntQ_eq] at this
  rw [hf]
  exact this

theorem MOK.ofU {B : Mch} {d m m' n n' : Nat} {rows : P Row n} {rows' : P Row n'} (hf : ∀ t, B d t = sel3 rows rows' t)
    (h : ∀ t < m, szQ10 0 m' (selQ (gtQ Row n rows t)) = true) (h' : ∀ t < m, szQ10 0 m' (selQ (gtQ Row n' rows' t)) = true) :
    MOK B 0 d m m' := by
  have key : ∀ {n : Nat} {rows : P Row n}, (∀ t < m, szQ10 0 m' (selQ (gtQ Row n rows t)) = true) → ∀ t < m, ∀ τ < 10,
      S (selR (rows.get t) τ) (fun y => y.1) ≤ 2 ^ (lenT τ + 0) ∧ ∀ y ∈ selR (rows.get t) τ, y.2 < m' := by
    intro n rows h t ht τ hτ
    have h1 := h t ht
    rw [gtQ_eq] at h1
    have := szQ_ok (alQ_use h1 hτ)
    rw [ntN_eq, Nat.zero_add, selQ_eq] at this
    exact this
  intro t ht τ hτ
  rw [hf]
  unfold sel3 len3
  split
  · rename_i h1; exact key h t ht τ h1
  · exact key h' t ht (τ - 3) (by omega)

/-- Blocks whose types can not occur, or with too many pawns. -/
theorem vac {cl a b c d : Nat} {p : Prop} (h : (admB cl a b c d && Nat.ble (ln [a, b, c, d]) 16) = false) :
    admB cl a b c d = true → ln [a, b, c, d] ≤ 16 → p := by
  intro h1 h2
  rw [h1, Nat.ble_eq_true_of_le h2] at h; cases h

theorem vac13 {cl b c d : Nat} {p : Nat → Prop}
    (h : ((List.range 13).all fun a => !(admB cl a b c d && Nat.ble (ln [a, b, c, d]) 16)) = true) :
    ∀ a < 13, admB cl a b c d = true → ln [a, b, c, d] ≤ 16 → p a := fun a ha =>
  vac (Bool.not_eq_true'  _ |>.mp (List.all_eq_true.1 h a (List.mem_range.2 ha)))

theorem vac169 {cl c d : Nat} {p : Nat → Nat → Prop}
    (h : ((List.range 13).all fun b => (List.range 13).all fun a => !(admB cl a b c d && Nat.ble (ln [a, b, c, d]) 16)) = true) :
    ∀ b < 13, ∀ a < 13, admB cl a b c d = true → ln [a, b, c, d] ≤ 16 → p b a := fun b hb =>
  vac13 (List.all_eq_true.1 h b (List.mem_range.2 hb))

/-! ## The machine -/

theorem ULe.baseC {c : Nat → Nat → Nat → Nat → Nat} {K : Nat} {T : Tab} {n : Nat} {U : P Nat n} {sg : Nat → Nat} {w : Nat} (UB : Mch)
    (h : ∀ q < 64, ((List.range 9).all fun f => chkB c K sg w T U q f) = true) :
    ULe (Hv (hC c K)) UB (fun t i => sg (i / 8) * dgT w U t (i / 8)) 0 T := fun π t ht _ i => Ep.ULe.baseC UB h π t ht [] i

/-- One machine: its certificate for the constants `c`. `N`: size of the table of the values at the end. -/
structure Mach7 (c : Nat → Nat → Nat → Nat → Nat) (K : Nat) (sg : Nat → Nat) (w : Nat) {n : Nat} (V : P Nat n) (B : Mch) (E E' : Nat) : Prop where
  rel : ∃ T, Rel (Hv (hC c K)) B (fun t i => sg (i / 8) * dgT w V t (i / 8)) 8 T (fun t => [(1, t)]) E E' ∧ Ix T ⟨0, 0, 0, 0⟩ 0
  pos : 0 < E

theorem Mach7.of {c : Nat → Nat → Nat → Nat → Nat} {K : Nat} {sg : Nat → Nat} {w n : Nat} {V : P Nat n} {B : Mch} {E E' : Nat} {T : Tab}
    (h : Rel (Hv (hC c K)) B (fun t i => sg (i / 8) * dgT w V t (i / 8)) 8 T (fun t => [(1, t)]) E E')
    (hT : Nat.beq (look T ⟨0, 0, 0, 0⟩) 1 = true) (hE : Nat.blt 0 E = true) : Mach7 c K sg w V B E E' :=
  ⟨⟨T, h, by decide, by decide, by decide, by decide, Nat.eq_of_beq_eq_true hT⟩, Nat.le_of_ble_eq_true hE⟩

/-- `Rel.step` for any constants. -/
theorem Rel.step7 {h : Nat → Nat → Nat → Nat → Nat} {B : Mch} {top : Nat → Nat → Nat} {k k' d m n n' p g f E E' : Nat} {T T' : Tab}
    {rows : P Row n} {rows' : P Row n'} {A : Nat → List (Nat × Nat)} (hR : Rel (Hv h) B top k T' A E E')
    (hd : Nat.beq d (7 - k) = true) (hk : Nat.beq k' (k + 1) = true) (hT : TabW d m T T' rows rows')
    (hB : ∀ t < m, ((List.range 13).all fun τ => cmpL p g f (flatA A (sel3 rows rows' t τ)) (B d t τ)) = true) :
    Rel (Hv h) B top k' T (fun t => [(1, t)]) (g * E) (E' * f) := by
  cases Nat.eq_of_beq_eq_true hd
  cases Nat.eq_of_beq_eq_true hk
  exact hR.step (Hv_dead h) hT fun t ht τ hτ => List.all_eq_true.1 (hB t ht) τ (List.mem_range.2 hτ)

end Chess.R7.W.C
