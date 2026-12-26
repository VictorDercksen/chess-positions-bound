import ChessBound.CountLV
import ChessBound.CountFast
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

def FpF (len o g : Nat) : Nat :=
  (S (List.range 10) fun q => chF (len - o - g) q * (B3 ^ kQ q *
    S (List.range (g + 1)) fun z => chF g z *
      S (List.range 11) fun v => chF (len - o - g - q) v *
        (B3 ^ kN (z + v) * hT.getD (len - q - v - g) 0))) % BB

theorem FpF_eq {len : Nat} (h : len < 31) (o : Nat) {g : Nat} (hg : g < 64) :
    FpF len o g % BB = Fp Hp len o g % BB := by
  unfold FpF Fp
  rw [Nat.mod_mod]
  apply S_mod; intro q
  rw [chF_eq (by omega)]
  apply mul_mod_congr; apply mul_mod_congr
  apply S_mod; intro z
  rw [chF_eq hg]
  apply mul_mod_congr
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

def C1 : Nat := 2 ^ 128

/-- All comparisons for one pawn configuration. -/
def chkX (u1 uC : List (List Nat)) (K a b m cc : Nat) : Bool :=
  Nat.blt (xjF u1 .black a b m K) C1 &&
  let x := xjF uC .black a b m K
  (List.range 225).all fun j => Nat.ble (x / C1 ^ j % C1) (cc * (3 ^ 8 * 7 ^ 8))

def get4 (t : List (List (List (List Nat)))) (K a b m : Nat) : Nat :=
  (((t.getD K []).getD a []).getD b []).getD m 0

/-- All comparisons for `K` men; `t` is the table `cc K`. -/
def chkK (tab : List Nat) (K : Nat) (t : List (List (List Nat))) : Bool :=
  let es := eT K
  let u1 := ujT tab K (ejT K 1 es)
  let uC := ujT tab K (ejT K C1 es)
  (List.range 9).all fun a => (List.range 9).all fun b => (List.range 9).all fun m =>
    !(Nat.ble m a && Nat.ble m b && Nat.ble (2 + K + 2 * (a + b)) (40 + m)) ||
      chkX u1 uC K a b m (((t.getD a []).getD b []).getD m 0)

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
    simp only [List.all_eq_true, List.mem_range] at hc
    have h1 := hc a (by omega) b (by omega) m (by omega)
    have b1 : Nat.ble m a = true := Nat.ble_eq_true_of_le hma
    have b2 : Nat.ble m b = true := Nat.ble_eq_true_of_le hmb
    have b3 : Nat.ble (2 + K + 2 * (a + b)) (40 + m) = true := Nat.ble_eq_true_of_le (by omega)
    rw [b1, b2, b3] at h1
    simp only [Bool.and_self, Bool.not_true, Bool.false_or, chkX, Bool.and_eq_true,
      List.all_eq_true, List.mem_range] at h1
    obtain ⟨h2, h3⟩ := h1
    rw [xjF_eq ht hl K 1, Nat.blt_eq] at h2
    exact letter_of_digits (fun j => (eT K).getD j 0) K C1 .black a b m _ (by omega)
      (by
        intro j hj y hy
        show (eT K).getD j 0 / _ % _ = _
        unfold eT
        rw [getD_map_range _ _ 0 hj, EpF_eq hK (by unfold oOf; omega) (by unfold gOf; omega) _,
          digit_mod _ _ hy])
      h2 (fun j hj => by
        have h4 := Nat.le_of_ble_eq_true (h3 j hj)
        rwa [xjF_eq ht hl K C1] at h4) o g h ho hg hh hs

/-- Bound on the weighted letterings read from a table. -/
def ccOf (t : List (List (List (List Nat)))) (c : Color) (K a b m : Nat) : Nat :=
  match c with
  | .black => get4 t K a b m
  | .white => get4 t K b a m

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
