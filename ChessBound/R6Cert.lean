import ChessBound.R6Step
/-!
# The certificate of the compression

The exact pawn states and the machine are two recursions of the same form (`CC`). `LL s` is the recursion with division by
`2 ^ s` (rounded down) in every step; for `s = 0` it is `CC`. For a list `K` of types of the last files, the values for all
`κ ∈ K` and all numbers of officers are packed in one number (`Pk`). The other files are treated one type at a time (`pre`).
-/

namespace Chess.R6
open Count R5

/-! ## Recursions -/

def LL (s : Nat) (B : Mch) (v : Nat → Nat → Nat) : Nat → Nat → List Nat → Nat → Nat
  | 0, t, _, n => v t n
  | k + 1, t, κ, n => (S (B (7 - k) t (κ.headD 0)) fun z => z.1 * LL s B v k z.2 κ.tail n) / 2 ^ s

theorem LL_zero (B : Mch) (v : Nat → Nat → Nat) (k t : Nat) (κ : List Nat) (n : Nat) :
    LL 0 B v k t κ n = CC B v k t κ n := by
  induction k generalizing t κ with
  | zero => rfl
  | succ k ih => simp only [LL, CC, ih, Nat.pow_zero, Nat.div_one]

theorem LL_le (s : Nat) (B : Mch) (v : Nat → Nat → Nat) (k t : Nat) (κ : List Nat) (n : Nat) :
    2 ^ (s * k) * LL s B v k t κ n ≤ CC B v k t κ n := by
  induction k generalizing t κ with
  | zero => simp [LL, CC]
  | succ k ih =>
    simp only [LL, CC]
    rw [Nat.mul_succ, Nat.pow_add, Nat.mul_assoc]
    refine Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)) ?_
    rw [← S_mul_left]
    refine S_mono fun z _ => ?_
    calc 2 ^ (s * k) * (z.1 * LL s B v k z.2 κ.tail n) = z.1 * (2 ^ (s * k) * LL s B v k z.2 κ.tail n) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ (ih _ _)

/-- Factors for the numbers of officers go through. -/
theorem CC_scale (B : Mch) (v : Nat → Nat → Nat) (σ : Nat → Nat) (k t : Nat) (κ : List Nat) (i : Nat) :
    CC B (fun t i => σ (i / 8) * v t (i / 8)) k t κ i = σ (i / 8) * CC B v k t κ (i / 8) := by
  induction k generalizing t κ with
  | zero => rfl
  | succ k ih =>
    simp only [CC, ih]
    rw [← S_mul_left]
    apply S_congr; intro z _; ac_rfl

/-- Sizes of a table of a machine with `m` functions before file `d` and `m'` after it. -/
def MOK (B : Mch) (s d m m' : Nat) : Prop :=
  ∀ t < m, ∀ τ < 10, S (B d t τ) (fun y => y.1) ≤ 2 ^ (lenT τ + s) ∧ ∀ y ∈ B d t τ, y.2 < m'

def ln (κ : List Nat) : Nat := S κ lenT

/-- All sizes: `N k` functions for the last `k` files. -/
def MAll (B : Mch) (s : Nat) (N : Nat → Nat) (kmax : Nat) : Prop := ∀ k < kmax, MOK B s (7 - k) (N (k + 1)) (N k)

theorem LL_bd {s : Nat} {B : Mch} {v : Nat → Nat → Nat} {N : Nat → Nat} {kmax M : Nat} (hB : MAll B s N kmax)
    (hv : ∀ t < N 0, ∀ n, v t n ≤ M) (k : Nat) (hk : k ≤ kmax) (t : Nat) (ht : t < N k) (κ : List Nat) (hl : κ.length = k)
    (hκ : ∀ τ ∈ κ, τ < 10) (n : Nat) : LL s B v k t κ n ≤ M * 2 ^ ln κ := by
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
      show _ = 2 ^ s * (M * 2 ^ (lenT τ + S κ lenT))
      rw [Nat.pow_add, Nat.pow_add]
      show _ * (M * 2 ^ S κ lenT) = _
      ac_rfl

/-! ## Packed values -/

/-- `V` packs `f t (pre ++ κ) n` for `κ ∈ K`, `n < 31`, in digits of `w` bits. -/
def Pk (w m : Nat) {n : Nat} (V : P Nat n) (f : Nat → List Nat → Nat → Nat) (pre : List Nat) (K : List (List Nat)) : Prop :=
  ∀ t < m, Dg w (V.get t) fun i => if i < 31 * K.length then f t (pre ++ K.getD (i / 31) []) (i % 31) else 0

theorem Dg.sm {w n : Nat} (hw : 1 ≤ w) (V : P Nat n) (g : Nat → Nat → Nat) (l : List (Nat × Nat))
    (h : ∀ y ∈ l, Dg w (V.get y.2) (g y.2)) (hs : ∀ i, S l (fun y => y.1 * g y.2 i) < 2 ^ w) :
    Dg w (sm V l) fun i => S l fun y => y.1 * g y.2 i := by
  rw [sm_eq]
  induction l with
  | nil => exact Dg.zero w
  | cons y l ih =>
    simp only [S_cons] at hs ⊢
    refine Dg.add hw ((h y List.mem_cons_self).mul' hw y.1 fun i => ?_) (ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
      fun i => ?_) hs
    · have := hs i; omega
    · have := hs i; omega

/-- Lists of `q` types with at most `cK` pawns. -/
def KB (q cK : Nat) (K : List (List Nat)) : Bool :=
  K.all fun κ => Nat.beq κ.length q && κ.all (fun τ => Nat.blt τ 10) && Nat.ble (ln κ) cK

theorem KB.at {q cK : Nat} {K : List (List Nat)} (h : KB q cK K = true) {j : Nat} (hj : j < K.length) :
    (K.getD j []).length = q ∧ (∀ τ ∈ K.getD j [], τ < 10) ∧ ln (K.getD j []) ≤ cK := by
  have hm : K.getD j [] ∈ K := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; exact List.getElem_mem hj
  have := List.all_eq_true.1 h _ hm
  simp only [Bool.and_eq_true, List.all_eq_true] at this
  exact ⟨Nat.eq_of_beq_eq_true this.1.1, fun τ hτ => Nat.le_of_ble_eq_true (this.1.2 τ hτ), Nat.le_of_ble_eq_true this.2⟩

/-- The types before `K`, and the size of the digits. -/
def preB (w M s q cK k : Nat) (pre : List Nat) : Bool :=
  Nat.beq (pre.length + q) k && pre.all (fun τ => Nat.blt τ 10) && Nat.blt (M * 2 ^ (ln pre + cK) * 2 ^ s) (2 ^ w)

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
  have hτ : τ < 10 := Nat.le_of_ble_eq_true p2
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
      rw [show 2 ^ (lenT τ + s) * (M * 2 ^ ln (pre ++ K.getD (i / 31) [])) =
        M * 2 ^ (lenT τ + ln (pre ++ K.getD (i / 31) [])) * 2 ^ s by rw [Nat.pow_add, Nat.pow_add]; ac_rfl]
      refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) ?_))
      rw [ln_append]
      show _ ≤ lenT τ + ln pre + cK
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

/-! ## Other operations on packed values -/

theorem low_mask (w N : Nat) : Dg w (2 ^ (w * N) - 1) fun i => if i < N then 2 ^ w - 1 else 0 := by
  intro i
  unfold dig
  have hp := Nat.two_pow_pos w
  rw [← Nat.pow_mul]
  by_cases h : i < N
  · simp only [h, ite_true]
    have e : 2 ^ (w * N) - 1 = 2 ^ (w * i) - 1 + 2 ^ (w * i) * (2 ^ w - 1 + 2 ^ w * (2 ^ (w * (N - i - 1)) - 1)) := by
      have e1 : 2 ^ (w * N) = 2 ^ (w * i) * (2 ^ w * 2 ^ (w * (N - i - 1))) := by
        rw [← Nat.pow_add, ← Nat.pow_add]; congr 1
        rw [show N = i + (1 + (N - i - 1)) by omega, Nat.mul_add, Nat.mul_add, Nat.mul_one]
        congr 3; omega
      have h1 := Nat.two_pow_pos (w * i)
      have h2 := Nat.two_pow_pos (w * (N - i - 1))
      rw [e1]
      generalize 2 ^ (w * (N - i - 1)) = c at *
      generalize 2 ^ (w * i) = a at *
      generalize 2 ^ w = b at *
      have e2 : b - 1 + b * (c - 1) = b * c - 1 := by
        rw [Nat.mul_sub, Nat.mul_one]
        have : b ≤ b * c := Nat.le_mul_of_pos_right _ h2
        omega
      rw [e2, Nat.mul_sub, Nat.mul_one]
      have : a ≤ a * (b * c) := Nat.le_mul_of_pos_right _ (Nat.mul_pos hp h2)
      omega
    have h1 := Nat.two_pow_pos (w * i)
    rw [e, Nat.add_mul_div_left _ _ h1, Nat.div_eq_of_lt (by omega), Nat.zero_add, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega)]
  · simp only [h, ite_false]
    rw [Nat.div_eq_of_lt, Nat.zero_mod]
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_left w (Nat.le_of_not_lt h))
    have := Nat.two_pow_pos (w * N)
    omega

/-- Only the first `c` lists. -/
theorem Pk.cut {w m n : Nat} {V : P Nat n} {f : Nat → List Nat → Nat → Nat} {pre : List Nat} {K K' : List (List Nat)}
    (h : Pk w m V f pre K) (hK : K' <+: K) {V' : P Nat n}
    (hV : ∀ t < m, V'.get t = Nat.land (V.get t) (2 ^ (w * (31 * K'.length)) - 1)) : Pk w m V' f pre K' := by
  obtain ⟨K2, rfl⟩ := hK
  intro t ht
  rw [hV t ht]
  refine ((h t ht).land ((low_mask w (31 * K'.length)).congr fun i => by simp only [decide_eq_true_eq]) (q := fun i => decide (i < 31 * K'.length)) |>.congr fun i => ?_)
  by_cases hi : i < 31 * K'.length
  · have hj : i / 31 < K'.length := by omega
    simp only [hi, decide_true, ite_true, List.length_append]
    rw [ite_eq_left (by omega), List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hj]
  · simp only [hi, decide_false, Bool.false_eq_true, ite_false]

/-- Two lists behind each other. -/
theorem Pk.cat {w m n : Nat} (hw : 1 ≤ w) {V1 V2 V' : P Nat n} {f : Nat → List Nat → Nat → Nat} {pre : List Nat}
    {K1 K2 : List (List Nat)} (h1 : Pk w m V1 f pre K1) (h2 : Pk w m V2 f pre K2)
    (hV : ∀ t < m, V'.get t = Nat.add (V1.get t) (Nat.shiftLeft (V2.get t) (w * (31 * K1.length)))) :
    Pk w m V' f pre (K1 ++ K2) := by
  intro t ht
  rw [hV t ht]
  have key : ∀ i, ((if i < 31 * K1.length then f t (pre ++ K1.getD (i / 31) []) (i % 31) else 0) +
      if 31 * K1.length ≤ i then (if i - 31 * K1.length < 31 * K2.length then
        f t (pre ++ K2.getD ((i - 31 * K1.length) / 31) []) ((i - 31 * K1.length) % 31) else 0) else 0) =
      if i < 31 * (K1 ++ K2).length then f t (pre ++ (K1 ++ K2).getD (i / 31) []) (i % 31) else 0 := by
    intro i
    rw [List.length_append]
    by_cases hi : i < 31 * K1.length
    · rw [ite_eq_left hi, ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_zero, List.getD_eq_getElem?_getD,
        List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
    · rw [ite_eq_right hi, ite_eq_left (by omega), Nat.zero_add]
      by_cases h3 : i - 31 * K1.length < 31 * K2.length
      · rw [ite_eq_left h3, ite_eq_left (by omega), List.getD_eq_getElem?_getD (l := K1 ++ K2),
          List.getElem?_append_right (by omega), ← List.getD_eq_getElem?_getD]
        rw [show i / 31 - K1.length = (i - 31 * K1.length) / 31 by omega, show (i - 31 * K1.length) % 31 = i % 31 by omega]
      · rw [ite_eq_right h3, ite_eq_right (by omega)]
  have h4 := (h2 t ht).shl (31 * K1.length)
  refine (Dg.add hw (h1 t ht) h4 fun i => ?_).congr key
  by_cases hi : i < 31 * K1.length
  · have : ¬ 31 * K1.length ≤ i := by omega
    have := (h1 t ht).lt i
    simp only [*, ite_false, Nat.add_zero]
    simpa [hi] using this
  · have := h4.lt i
    simp only [hi, ite_false, Nat.zero_add]
    exact this

/-- One list of types: before or behind. -/
theorem Pk.assoc {w m n : Nat} {V : P Nat n} {f : Nat → List Nat → Nat → Nat} {κ : List Nat}
    (h : Pk w m V f κ [[]]) : Pk w m V f [] [κ] := by
  intro t ht
  refine (h t ht).congr fun i => ?_
  simp only [List.length_cons, List.length_nil]
  by_cases hi : i < 31 * (0 + 1)
  · rw [ite_eq_left hi, ite_eq_left hi]
    have : i / 31 = 0 := by omega
    rw [this]; simp
  · rw [ite_eq_right hi, ite_eq_right hi]

theorem Pk.base {w m n : Nat} {V : P Nat n} {s : Nat} {B : Mch} {v : Nat → Nat → Nat}
    (h : ∀ t < m, Dg w (V.get t) (v t)) (h0 : ∀ t < m, ∀ n, 31 ≤ n → v t n = 0) : Pk w m V (LL s B v 0) [] [[]] := by
  intro t ht
  refine (h t ht).congr fun i => ?_
  simp only [List.length_cons, List.length_nil]
  by_cases hi : i < 31 * (0 + 1)
  · rw [ite_eq_left hi, Nat.mod_eq_of_lt (by omega)]; rfl
  · rw [ite_eq_right hi]; exact h0 t ht i (by omega)

/-! ## Comparison of all digits -/

theorem dig_land (w x y i : Nat) : dig w (Nat.land x y) i = Nat.land (dig w x i) (dig w y i) := by
  show dig w (x &&& y) i = dig w x i &&& dig w y i
  unfold dig
  rw [← Nat.pow_mul, Nat.and_div_two_pow, Nat.and_mod_two_pow]

/-- `x` and `y` have small digits; one subtraction compares all of them. -/
theorem cmp_digits {w N x y Hg : Nat} {f g : Nat → Nat} (hw : 1 ≤ w) (hx : Dg w x f) (hy : Dg w y g)
    (hH : Dg w Hg fun i => if i < N then 2 ^ (w - 1) else 0) (hf : ∀ i, f i < 2 ^ (w - 1)) (hg : ∀ i, g i < 2 ^ (w - 1))
    (hf0 : ∀ i, N ≤ i → f i = 0) (h : Nat.beq (Nat.land (Nat.sub (Nat.add y Hg) x) Hg) Hg = true) (i : Nat) :
    f i ≤ g i := by
  have hW : 2 ^ w = 2 ^ (w - 1) + 2 ^ (w - 1) := by
    rw [← Nat.two_mul, ← Nat.pow_succ']; congr 1; omega
  have hp := Nat.two_pow_pos (w - 1)
  have h1 : Dg w (y + Hg) fun i => g i + if i < N then 2 ^ (w - 1) else 0 := hy.add hw hH fun i => by
    have := hg i; split <;> omega
  -- the number with the digits of the difference
  let d : Nat → Nat := fun i => (g i + if i < N then 2 ^ (w - 1) else 0) - f i
  have hle : ∀ i, f i ≤ g i + if i < N then 2 ^ (w - 1) else 0 := by
    intro i
    by_cases hi : i < N
    · have := hf i; simp only [hi, ite_true]; omega
    · rw [hf0 i (by omega)]; exact Nat.zero_le _
  have hd : ∀ i, d i < 2 ^ w := fun i => Nat.lt_of_le_of_lt (Nat.sub_le _ _) (h1.lt i)
  obtain ⟨D, hD⟩ : ∃ D, Dg w D d := by
    refine ⟨_, Dg.of_sum (n := y + Hg) d hd fun i hi => ?_⟩
    have h2 : _ = g i + if i < N then 2 ^ (w - 1) else 0 := h1 i
    rw [dig_big (Nat.lt_of_lt_of_le (lt_base_pow hw (y + Hg)) (Nat.pow_le_pow_right (Nat.two_pow_pos w) hi)) (Nat.le_refl _)] at h2
    show (g i + if i < N then 2 ^ (w - 1) else 0) - f i = 0
    rw [← h2, Nat.zero_sub]
  have hs : D + x = y + Hg := by
    refine Dg.inj hw (Dg.add hw hD hx fun i => ?_) (h1.congr fun i => ?_)
    · have := hle i
      have := h1.lt i
      show (g i + if i < N then 2 ^ (w - 1) else 0) - f i + f i < 2 ^ w
      omega
    · have := hle i
      show _ = (g i + if i < N then 2 ^ (w - 1) else 0) - f i + f i
      omega
  have hD' : Nat.sub (Nat.add y Hg) x = D := by
    show y + Hg - x = D
    omega
  rw [hD'] at h
  have h2 := Nat.eq_of_beq_eq_true h
  have h3 := dig_land w D Hg i
  rw [h2, hD i, hH i] at h3
  by_cases hi : i < N
  · simp only [hi, ite_true] at h3
    have h4 : 2 ^ (w - 1) ≤ d i := by
      have : Nat.land (d i) (2 ^ (w - 1)) ≤ d i := Nat.and_le_left
      omega
    have h5 := hle i
    have h6 : d i = g i + 2 ^ (w - 1) - f i := by show _ - _ = _; simp only [hi, ite_true]
    simp only [hi, ite_true] at h5
    omega
  · rw [hf0 i (by omega)]; exact Nat.zero_le _

end Chess.R6
