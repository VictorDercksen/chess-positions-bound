import ChessBound.CountLV
import ChessBound.CountFast
import ChessBound.CountMask
import ChessBound.CountCC
/-!
# Kernel-friendly check of the letter bound
-/

namespace Chess.Count

theorem bwF_eq {N : Nat} (h : N < 64) (b s : Nat) : bwF N b s = bw N b s := by
  unfold bwF bw mono bal
  rw [chF_eq h, chF_eq (show N / 2 < 64 by omega), chF_eq (show N - N / 2 < 64 by omega)]

def HpF (N : Nat) : Nat :=
  S (List.range 11) fun b => S [0, 1] fun s => bwF N b s * B3 ^ kB b s

theorem HpF_eq {N : Nat} (h : N < 64) : HpF N = Hp N := by
  unfold HpF Hp Bsum; simp only [bwF_eq h]

/-- Only the first 144 digits matter. -/
def BB : Nat := B3 ^ 144

theorem S_mod {α : Type u} (l : List α) (f g : α → Nat) (M : Nat)
    (h : ∀ x, f x % M = g x % M) : S l f % M = S l g % M := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [S_cons, S_cons, Nat.add_mod, h a, ih, ← Nat.add_mod]

theorem mul_mod_congr {a b M : Nat} (c : Nat) (h : a % M = b % M) : c * a % M = c * b % M := by
  rw [Nat.mul_mod, h, ← Nat.mul_mod]

theorem digit_mod (T y : Nat) (hy : y < 144) : T % BB / B3 ^ y % B3 = T / B3 ^ y % B3 := by
  unfold BB
  have h1 : 144 = y + (1 + (143 - y)) := by omega
  rw [h1, Nat.pow_add, Nat.mod_mul_right_div_self, Nat.pow_add, Nat.pow_one, Nat.mod_mul_right_mod]

def hT : List Nat := (List.range 31).map fun N => HpF N % BB

/-- Rooks on diagonal blockers, for `v` rooks elsewhere. -/
def Zr (g v : Nat) : Nat := S (List.range (g + 1)) fun z => chF g z * B3 ^ kN (z + v)

def zT : List (List Nat) := (List.range 5).map fun g => (List.range 11).map fun v => Zr g v

def FpF (len o g : Nat) : Nat :=
  (S (List.range 10) fun q => chF (len - o - g) q * (B3 ^ kQ q *
    S (List.range 11) fun v => chF (len - o - g - q) v *
      ((zT.getD g []).getD v 0 * hT.getD (len - q - v - g) 0))) % BB

theorem FpF_eq {len : Nat} (h : len < 31) (o : Nat) {g : Nat} (hg : g < 5) :
    FpF len o g % BB = Fp Hp len o g % BB := by
  unfold FpF Fp
  rw [Nat.mod_mod]
  apply S_mod; intro q
  rw [chF_eq (by omega)]
  apply mul_mod_congr; apply mul_mod_congr
  have e : (S (List.range (g + 1)) fun z => ch g z * S (List.range 11) fun v =>
      ch (len - o - g - q) v * (B3 ^ kN (z + v) * Hp (len - q - v - g))) =
      S (List.range 11) fun v => ch (len - o - g - q) v *
        ((S (List.range (g + 1)) fun z => ch g z * B3 ^ kN (z + v)) * Hp (len - q - v - g)) := by
    simp only [← S_mul_left, ← S_mul_right]
    rw [S_comm]
    apply S_congr; intro v _; apply S_congr; intro z _; ac_rfl
  rw [e]
  have e2 : ∀ v ∈ List.range 11, (zT.getD g []).getD v 0 =
      S (List.range (g + 1)) fun z => ch g z * B3 ^ kN (z + v) := by
    intro v hv
    rw [List.mem_range] at hv
    unfold zT
    rw [getD_map_range _ _ 0 hg, getD_map_range _ _ 0 hv]
    unfold Zr
    apply S_congr; intro z _; rw [chF_eq (by omega)]
  rw [S_congr (l := List.range 11) (g := fun v => chF (len - o - g - q) v *
    ((S (List.range (g + 1)) fun z => ch g z * B3 ^ kN (z + v)) * hT.getD (len - q - v - g) 0))
    fun v hv => by rw [e2 v hv]]
  apply S_mod; intro v
  rw [chF_eq (by omega)]
  apply mul_mod_congr; apply mul_mod_congr
  unfold hT
  rw [getD_map_range _ _ 0 (by omega), HpF_eq (by omega), Nat.mod_mod]

def fT : List (List (List Nat)) :=
  (List.range 31).map fun len => (List.range 5).map fun o => (List.range 5).map fun g => FpF len o g

def EpF (K o g h : Nat) : Nat :=
  (S (List.range (o + 1)) fun x => chF o x * S (List.range (g + 1)) fun y => chF g y *
    S (List.range 11) fun w => chF (K - o - g - h) w *
      (B3 ^ kN (x + y + w) * ((fT.getD (K - (x + y + w)) []).getD (o - x) []).getD (g - y) 0)) % BB

theorem EpF_eq {K o g : Nat} (hK : K < 31) (ho : o < 5) (hg : g < 5) (h : Nat) :
    EpF K o g h = LVp K o g h % BB := by
  rw [LVp_eq]
  unfold EpF Ep
  apply S_mod; intro x
  rw [chF_eq (by omega)]
  apply mul_mod_congr
  apply S_mod; intro y
  rw [chF_eq (by omega)]
  apply mul_mod_congr
  apply S_mod; intro w
  rw [chF_eq (by omega)]
  apply mul_mod_congr; apply mul_mod_congr
  unfold fT
  rw [getD_map_range _ _ 0 (by omega), getD_map_range _ _ 0 (by omega),
    getD_map_range _ _ 0 (by omega), FpF_eq (by omega) _ (by omega)]

/-- Packed letter sums for all class sizes. -/
def eT (K : Nat) : List Nat := (List.range 225).map fun j => EpF K (oOf j) (gOf j) (hOf j)

/-- Own men read from the material table. -/
def AoF (tab : List Nat) (N eo : Nat) : Nat := if N < 16 then Ad tab N (16 * eo + N) else 0

theorem AoF_eq {tab : List Nat} (ht : tabOK tab) (hl : 16 ≤ tab.length) (N eo : Nat) :
    AoF tab N eo = Ao N eo := by
  unfold AoF Ao
  split
  · rw [Ad_eq ht (by omega)]
  · rfl

def ejT (K C : Nat) (es : List Nat) : List Nat :=
  (List.range 144).map fun key => EJ (fun j => es.getD j 0) K C key

def ujT (tab : List Nat) (K : Nat) (ej : List Nat) : List (List Nat) :=
  (List.range 9).map fun e => (List.range 9).map fun eo =>
    S (List.range 16) fun k => ej.getD (16 * e + k) 0 * AoF tab (K - k) eo

def xjF (u : List (List Nat)) (c : Color) (a b m K : Nat) : Nat :=
  S (List.range 9) fun e => S (List.range 9) fun eo =>
    if cnd c a b m K e eo then (u.getD e []).getD eo 0 else 0

theorem xjF_eq {tab : List Nat} (ht : tabOK tab) (hl : 16 ≤ tab.length) (K C : Nat)
    (c : Color) (a b m : Nat) :
    xjF (ujT tab K (ejT K C (eT K))) c a b m K =
      XJ (UJ (EJ (fun j => (eT K).getD j 0) K C) K) c a b m K := by
  unfold xjF XJ ujT UJ
  apply S_congr; intro e he
  apply S_congr; intro eo heo
  rw [List.mem_range] at he heo
  split
  · rw [getD_map_range _ _ 0 he, getD_map_range _ _ 0 heo]
    apply S_congr; intro k hk
    rw [List.mem_range] at hk
    rw [AoF_eq ht hl]
    unfold ejT
    rw [getD_map_range _ _ 0 (by omega)]
  · rfl

def C1 : Nat := 2 ^ 224

/-- All digits equal to one. -/
def ones : Nat := S (List.range 225) fun j => 1 * C1 ^ j

/-- Prefix sums over the own excess. -/
def pre (u : List (List Nat)) : List (List Nat) :=
  (List.range 9).map fun e => (List.range 9).map fun s =>
    S (List.range (s + 1)) fun eo => (u.getD e []).getD eo 0

/-- `xjF` from prefix sums (black king safe). -/
def xjP (p : List (List Nat)) (a b m K : Nat) : Nat :=
  let t := 38 + m - K - 2 * (a + b)
  S (List.range (9 - a)) fun e => if e ≤ t then (p.getD e []).getD (min (8 - b) (t - e)) 0 else 0

theorem xjP_eq (u : List (List Nat)) (a b m K : Nat) (ha : a ≤ 8) (hb : b ≤ 8)
    (hK : 2 + K + 2 * (a + b) ≤ 40 + m) : xjP (pre u) a b m K = xjF u .black a b m K := by
  unfold xjP xjF
  simp only
  rw [← S_ite_range 9 (9 - a) (by omega)]
  apply S_congr; intro e he
  rw [List.mem_range] at he
  by_cases h1 : e < 9 - a
  · rw [ite_eq_left h1]
    by_cases h2 : e ≤ 38 + m - K - 2 * (a + b)
    · rw [ite_eq_left h2]
      unfold pre
      rw [getD_map_range _ _ 0 he, getD_map_range _ _ 0 (by omega), ← S_ite_range 9 _ (by omega)]
      apply S_congr; intro eo _
      have : cnd .black a b m K e eo = true ↔
          eo < min (8 - b) (38 + m - K - 2 * (a + b) - e) + 1 := by
        unfold cnd; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
      by_cases h3 : eo < min (8 - b) (38 + m - K - 2 * (a + b) - e) + 1
      · rw [ite_eq_left h3, ite_eq_left (this.2 h3)]
      · rw [ite_eq_right h3, ite_eq_right (fun h => h3 (this.1 h))]
    · rw [ite_eq_right h2]
      symm; apply S_eq_zero; intro eo _
      apply ite_eq_right
      unfold cnd; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  · rw [ite_eq_right h1]
    symm; apply S_eq_zero; intro eo _
    apply ite_eq_right
    unfold cnd; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega

/-- Sum of all entries. -/
def tot81 (u : List (List Nat)) : Nat :=
  S (List.range 9) fun e => S (List.range 9) fun eo => (u.getD e []).getD eo 0

theorem xjF_le (u : List (List Nat)) (c : Color) (a b m K : Nat) : xjF u c a b m K ≤ tot81 u := by
  unfold xjF tot81
  apply S_mono; intro e _; apply S_mono; intro eo _; split
  · exact Nat.le_refl _
  · exact Nat.zero_le _

/-- Comparison of all digits of `x` with `L`, using the top bit of every digit. -/
def cmpD (x L : Nat) : Bool :=
  Nat.blt L (2 ^ 223) &&
  Nat.beq ((x + (2 ^ 223 - 1 - L) * ones) &&& (ones <<< 223)) 0

theorem top_bit {x i : Nat} (h : x < 2 ^ (i + 1)) (h0 : x &&& 2 ^ i = 0) : x < 2 ^ i := by
  have hb : x.testBit i = false := by
    have := congrArg (fun y => y.testBit i) h0
    simpa [Nat.testBit_and, Nat.testBit_two_pow_self] using this
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at hb
  have h1 : x / 2 ^ i < 2 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide)), Nat.mul_comm, ← Nat.pow_succ]; exact h
  have h2 : x / 2 ^ i = 0 := by generalize x / 2 ^ i = y at hb h1 ⊢; omega
  rcases Nat.div_eq_zero_iff.1 h2 with h3 | h3
  · have : 0 < 2 ^ i := Nat.pow_pos (by decide)
    omega
  · exact h3

theorem cmpD_ok (d : Nat → Nat) (L : Nat) (hd : ∀ j, d j < 2 ^ 223)
    (h : cmpD (S (List.range 225) fun j => d j * C1 ^ j) L = true) (j : Nat) (hj : j < 225) :
    d j ≤ L := by
  unfold cmpD at h
  rw [Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨hL, h⟩ := h
  have h := Nat.eq_of_beq_eq_true h
  have e1 : (S (List.range 225) fun j => d j * C1 ^ j) + (2 ^ 223 - 1 - L) * ones =
      S (List.range 225) fun j => (d j + (2 ^ 223 - 1 - L)) * C1 ^ j := by
    unfold ones
    rw [← S_mul_left, ← S_add]
    apply S_congr; intro i _; rw [Nat.one_mul, Nat.add_mul]
  have e2 : ones <<< 223 = S (List.range 225) fun j => 2 ^ 223 * C1 ^ j := by
    unfold ones
    rw [Nat.shiftLeft_eq, ← S_mul_right]
    apply S_congr; intro i _; rw [Nat.one_mul, Nat.mul_comm]
  rw [e1, e2] at h
  have h1 := congrArg (fun x => x / 2 ^ (224 * j) % 2 ^ 224) h
  simp only [Nat.and_div_two_pow, Nat.and_mod_two_pow, Nat.zero_div, Nat.zero_mod] at h1
  rw [Nat.pow_mul] at h1
  have hc : (2 : Nat) ^ 224 = C1 := rfl
  have hp : (2 : Nat) ^ 224 = 2 ^ 223 + 2 ^ 223 := by decide +kernel
  rw [hc, digits_range _ _ (fun i => by have := hd i; rw [← hc]; omega),
    digits_range (fun _ => 2 ^ 223) _ (fun _ => by rw [← hc]; omega), ite_eq_left hj,
    ite_eq_left hj] at h1
  have := top_bit (i := 223) (by have := hd j; omega) h1
  omega

/-- All comparisons for `K` men; `t` is the table `cc K`. -/
def chkK (tab : List Nat) (K : Nat) (t : List (List (List Nat))) : Bool :=
  let ej := ejT K C1 (eT K)
  let p := pre (ujT tab K ej)
  Nat.blt (tot81 (ujT tab K (ej.map fun x => x % (C1 - 1)))) (2 ^ 223) &&
  (List.range 9).all fun a => (List.range 9).all fun b => (List.range 9).all fun m =>
    !(Nat.ble m a && Nat.ble m b && Nat.ble (2 + K + 2 * (a + b)) (40 + m)) ||
      cmpD (xjP p a b m K) (((t.getD a []).getD b []).getD m 0 * (3 ^ 8 * 7 ^ 8))

theorem lam_le (K j : Nat) (hj : j < 225) : lam K j ≤ 4 ^ 8 * 8 ^ 8 * (3 ^ 8 * 7 ^ 8) := by
  unfold lam
  split
  · have h1 : oOf j + gOf j ≤ 8 := by unfold oOf gOf; omega
    have h2 : hOf j ≤ 8 := by unfold hOf; omega
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) h1)
      (Nat.pow_le_pow_right (by decide) h2)) (Nat.mul_le_mul
      (Nat.pow_le_pow_right (by decide) (by omega)) (Nat.pow_le_pow_right (by decide) (by omega)))
  · exact Nat.zero_le _

theorem EJ_mod (E : Nat → Nat) (K key : Nat) : EJ E K C1 key % (C1 - 1) = EJ E K 1 key := by
  unfold EJ
  rw [S_mod_pred _ (fun j => lam K j * (E j / B3 ^ key % B3)) (fun j => j) C1 (by decide +kernel)]
  · apply S_congr; intro j _; rw [Nat.one_pow, Nat.mul_one]
  · refine Nat.lt_of_le_of_lt (S_le_const _ _ (4 ^ 8 * 8 ^ 8 * (3 ^ 8 * 7 ^ 8) * B3) ?_) ?_
    · intro j hj
      rw [List.mem_range] at hj
      exact Nat.mul_le_mul (lam_le K j hj) (Nat.le_of_lt (Nat.mod_lt _ (by decide +kernel)))
    · rw [List.length_range]; decide +kernel

theorem ejT_mod' (K C M : Nat) (es : List Nat)
    (h : ∀ E key, EJ E K C key % M = EJ E K 1 key) :
    (ejT K C es).map (fun x => x % M) = ejT K 1 es := by
  unfold ejT
  rw [List.map_map]
  apply List.map_congr_left; intro key _
  exact h _ _

theorem ejT_mod (K : Nat) (es : List Nat) :
    (ejT K C1 es).map (fun x => x % (C1 - 1)) = ejT K 1 es :=
  ejT_mod' K C1 (C1 - 1) es fun E key => EJ_mod E K key

theorem LV_zero (K o g h : Nat) (φ : Nat → Nat → Nat) (h0 : ∀ k e, φ k e = 0) :
    LV K o g h φ = 0 := by
  obtain ⟨l, hl, _⟩ := LV_lin K o g h
  rw [hl φ]; apply S_eq_zero; intro t _; rw [h0, Nat.mul_zero]

theorem ownV_zero' (c : Color) (a b m K : Nat) (h : ¬ 2 + K + 2 * (a + b) ≤ 40 + m ∨ 8 < a ∨ 8 < b)
    (k e : Nat) : ownV c a b m K k e = 0 := by
  unfold ownV ownS
  split
  case isFalse => rfl
  apply S_eq_zero; intro eo _
  have : cnd c a b m K e eo = false := by
    cases hc : cnd c a b m K e eo with
    | false => rfl
    | true =>
      exfalso
      unfold cnd at hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      cases c <;> simp only at hc <;> omega
  simp [this]

theorem ownV_large (c : Color) (a b m K : Nat) (hK : 31 ≤ K) (k e : Nat) (hk : k ≤ e + 7) :
    ownV c a b m K k e = 0 := by
  by_cases he : 8 < e
  · exact ownV_zero c a b m K k e he
  · unfold ownV ownS
    rw [ite_eq_right (by omega)]

theorem cnd_swap (a b m K e eo : Nat) : cnd .white a b m K e eo = cnd .black b a m K e eo := by
  unfold cnd; rw [Nat.add_comm a b]

theorem ownV_swap (a b m K k e : Nat) : ownV .white a b m K k e = ownV .black b a m K k e := by
  unfold ownV; simp only [cnd_swap]

theorem chkK_ok {tab : List Nat} (ht : tabOK tab) (hl : 16 ≤ tab.length) {K : Nat} (hK : K < 31)
    {t : List (List (List Nat))} (hc : chkK tab K t = true) (a b m : Nat) (hma : m ≤ a) (hmb : m ≤ b)
    (o g h : Nat) (ho : o ≤ 4) (hg : g ≤ 4) (hh : h ≤ 8) (hs : o + g + h ≤ K) :
    LV K o g h (ownV .black a b m K) * (4 ^ (o + g) * 8 ^ h) ≤
      ((t.getD a []).getD b []).getD m 0 * (3 ^ (o + g) * 7 ^ h) := by
  by_cases hz : ¬ 2 + K + 2 * (a + b) ≤ 40 + m ∨ 8 < a ∨ 8 < b
  · rw [LV_zero K o g h _ (ownV_zero' .black a b m K hz), Nat.zero_mul]; exact Nat.zero_le _
  · unfold chkK at hc
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hc
    obtain ⟨hc0, hc⟩ := hc
    rw [ejT_mod, Nat.blt_eq] at hc0
    have h1 := hc a (by omega) b (by omega) m (by omega)
    have b1 : Nat.ble m a = true := Nat.ble_eq_true_of_le hma
    have b2 : Nat.ble m b = true := Nat.ble_eq_true_of_le hmb
    have b3 : Nat.ble (2 + K + 2 * (a + b)) (40 + m) = true := Nat.ble_eq_true_of_le (by omega)
    rw [b1, b2, b3] at h1
    simp only [Bool.and_self, Bool.not_true, Bool.false_or] at h1
    rw [xjP_eq _ a b m K (by omega) (by omega) (by omega), xjF_eq ht hl K C1] at h1
    have hE : ∀ j < 225, ∀ y < 144, (fun j => (eT K).getD j 0) j / B3 ^ y % B3 =
        LVp K (oOf j) (gOf j) (hOf j) / B3 ^ y % B3 := by
      intro j hj y hy
      show (eT K).getD j 0 / _ % _ = _
      unfold eT
      rw [getD_map_range _ _ 0 hj, EpF_eq hK (by unfold oOf; omega) (by unfold gOf; omega) _,
        digit_mod _ _ hy]
    have h2 : XJ (UJ (EJ (fun j => (eT K).getD j 0) K 1) K) .black a b m K < 2 ^ 223 := by
      rw [← xjF_eq ht hl K 1]
      exact Nat.lt_of_le_of_lt (xjF_le _ _ _ _ _ _) hc0
    have hsum := h2
    rw [XJ_eq _ K 1 .black a b m (by omega) hE] at hsum
    simp only [Nat.one_pow, Nat.mul_one] at hsum
    let d : Nat → Nat := fun j => if j < 225 then
      lam K j * LV K (oOf j) (gOf j) (hOf j) (ownV .black a b m K) else 0
    have hdS : (S (List.range 225) fun j => lam K j * LV K (oOf j) (gOf j) (hOf j)
        (ownV .black a b m K) * C1 ^ j) = S (List.range 225) fun j => d j * C1 ^ j := by
      apply S_congr; intro j hj
      rw [List.mem_range] at hj
      simp only [d]; rw [ite_eq_left hj]
    have hd : ∀ j, d j < 2 ^ 223 := by
      intro j
      simp only [d]
      by_cases hj : j < 225
      · rw [ite_eq_left hj]
        exact Nat.lt_of_le_of_lt (S_le_of_mem (List.mem_range.2 hj) fun j =>
          lam K j * LV K (oOf j) (gOf j) (hOf j) (ownV .black a b m K)) hsum
      · rw [ite_eq_right hj]; exact Nat.pow_pos (by decide)
    have h3 := h1
    rw [XJ_eq _ K C1 .black a b m (by omega) hE, hdS] at h3
    have hall := cmpD_ok d _ hd h3
    have hC2 : (2 : Nat) ^ 223 ≤ C1 := by decide +kernel
    refine letter_of_digits (fun j => (eT K).getD j 0) K C1 .black a b m _ (by omega) hE
      (Nat.lt_of_lt_of_le h2 hC2) (fun j hj => ?_) o g h ho hg hh hs
    rw [XJ_eq _ K C1 .black a b m (by omega) hE, hdS,
      digits_range d C1 (fun i => Nat.lt_of_lt_of_le (hd i) hC2), ite_eq_left hj]
    exact hall j hj

theorem cls_sum (ps : List (Cls × Sq)) : cO ps + cG ps + cH ps ≤ ps.length := by
  have := len_split ps; omega

theorem letterBound_of_chk {tab : List Nat} (ht : tabOK tab) (hl : 16 ≤ tab.length)
    (t : List (List (List (List Nat)))) (h : ∀ K < 31, chkK tab K (t.getD K []) = true) (c : Color) :
    LetterBound c (ccOf t c) := by
  intro ps a b m hma hmb hO hG hH
  refine Nat.le_trans (Nat.mul_le_mul_right _ (asg_G2 c ps a b m)) ?_
  by_cases hK : ps.length < 31
  · cases c with
    | black => exact chkK_ok ht hl hK (h _ hK) a b m hma hmb _ _ _ hO hG hH (cls_sum ps)
    | white =>
      have : ownV .white a b m ps.length = ownV .black b a m ps.length := by
        funext k e; exact ownV_swap a b m _ k e
      rw [this]
      exact chkK_ok ht hl hK (h _ hK) b a m hmb hma _ _ _ hO hG hH (cls_sum ps)
  · obtain ⟨l, h1, h2⟩ := LV_lin ps.length (cO ps) (cG ps) (cH ps)
    rw [h1, S_eq_zero, Nat.zero_mul]
    · exact Nat.zero_le _
    · intro t ht; rw [ownV_large c a b m _ (by omega) _ _ (h2 t ht), Nat.mul_zero]

end Chess.Count
