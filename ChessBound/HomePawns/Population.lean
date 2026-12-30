import ChessBound.HomePawns.Formula

/-! Count bits in parallel. At level k each aligned block of width 2^k
holds the population of that block in the original integer. -/
namespace Chess.HomePawns.Bits

def low (n : Nat) := (1 <<< n) - 1

@[simp] theorem low_bit (n i : Nat) : (low n).testBit i = decide (i < n) := by
  simp [low, Nat.shiftLeft_eq, Nat.testBit_two_pow_sub_one]

def tiles (w x : Nat) : Nat → Nat
  | 0 => x &&& low w
  | n+1 =>
    let y := tiles w x n
    y ||| (y <<< (w * 2^n))

theorem tiles_bit (w x n i : Nat) :
    (tiles w x n).testBit i = (decide (i < w * 2^n) && x.testBit (i % w)) := by
  induction n generalizing i with
  | zero =>
    by_cases h : i < w
    · simp [tiles, Nat.testBit_and, h, Nat.mod_eq_of_lt h]
    · simp [tiles, Nat.testBit_and, h]
  | succ n ih =>
    rw [tiles, Nat.testBit_or, Nat.testBit_shiftLeft, ih, ih, Nat.pow_succ, ← Nat.mul_assoc]
    by_cases h : i < w * 2^n
    · simp [h, show ¬i ≥ w * 2^n by omega, show i < w * 2^n * 2 by omega]
    · have modEq : (i - w * 2^n) % w = i % w := by
        have e := Nat.add_mul_mod_self_left (i - w * 2^n) w (2^n)
        rw [Nat.sub_add_cancel (by omega)] at e
        exact e.symm
      simp [h, show i ≥ w * 2^n by omega, modEq,
        show i - w * 2^n < w * 2^n ↔ i < w * 2^n * 2 by omega]

def half (w n x : Nat) := x &&& tiles (w+w) (low w) n

theorem half_bit (w n x i : Nat) :
    (half w n x).testBit i =
      (x.testBit i && (decide (i < (w+w)*2^n) && decide (i%(w+w) < w))) := by
  simp [half, Nat.testBit_and, tiles_bit]

private theorem carry (a k : Nat) (h : a.testBit k = false) :
    a % 2^(k+1) < 2^k := by
  have eq : a % 2^(k+1) = a % 2^k := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases e : i = k
    · simp [Nat.testBit_mod_two_pow, e, h]
    simp [Nat.testBit_mod_two_pow, show i < k + 1 ↔ i < k by omega]
  rw [eq]
  exact Nat.mod_lt _ (Nat.pow_pos (by decide))

private theorem add_div (a b k : Nat) (h : ∀ j, k = j+1 →
    a.testBit j = false ∧ b.testBit j = false) :
    (a+b) >>> k = (a >>> k) + (b >>> k) := by
  cases k with
  | zero => simp
  | succ j =>
    simp only [Nat.shiftRight_eq_div_pow]
    have ha := carry _ _ (h j rfl).1
    have hb := carry _ _ (h j rfl).2
    have lt : a % 2^(j+1) + b % 2^(j+1) < 2^(j+1) := by
      conv => rhs; rw [Nat.pow_succ]
      omega
    generalize hm : 2^(j+1) = m at *
    have eq : a+b = a%m + b%m + m*(a/m + b/m) := by
      rw [Nat.mul_add]
      have := Nat.div_add_mod a m
      have := Nat.div_add_mod b m
      omega
    rw [eq, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt lt, Nat.zero_add]

def chunk (x w i : Nat) := (x >>> (i*w)) % 2^w

private theorem extract (w n x i d : Nat) (hi : i < 2^n) :
    chunk (half w n (x >>> d)) (w+w) i =
      (x >>> (d+i*(w+w))) % 2^w := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [chunk, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, half_bit,
    Nat.testBit_shiftRight, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.add_assoc]
  by_cases hj : j < w+w
  · have a := Nat.mul_le_mul_right (w+w) hi
    rw [Nat.succ_mul, Nat.mul_comm i, Nat.mul_comm (2^n)] at a
    rw [Nat.add_comm (i*(w+w)), Nat.mul_comm i, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hj]
    simp [hj, show j + (w+w)*i < (w+w)*2^n by omega, Bool.and_comm]
  · simp [hj, show ¬j < w by omega]

def layer (x w n : Nat) := half w n x + half w n (x >>> w)

theorem layer_spec (x w n i : Nat) (hw : 0 < w) (hi : i < 2^n) :
    chunk (layer x w n) (w+w) i = chunk x w (i+i) + chunk x w (i+i+1) := by
  have zero (a j : Nat) (e : i*(w+w) = j+1) : (half w n a).testBit j = false := by
    cases i with
    | zero => simp at e
    | succ i =>
      rw [Nat.succ_mul] at e
      have eq : j = (w+w-1) + (w+w)*i := by rw [Nat.mul_comm _ i]; omega
      rw [half_bit, eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      simp [show ¬ w+w-1 < w by omega]
  have get := extract w n x i 0 hi
  simp only [Nat.shiftRight_zero, Nat.zero_add] at get
  have get' := extract w n x i w hi
  unfold chunk at get get' ⊢
  rw [layer, add_div _ _ _ (fun j h => ⟨zero _ j h,zero _ j h⟩),
    Nat.add_mod, get, get', show (i+i)*w = i*(w+w) by rw [Nat.add_mul,Nat.mul_add],
    show (i+i+1)*w = w+i*(w+w) by rw [Nat.succ_mul,Nat.add_mul,Nat.mul_add,Nat.add_comm _ w]]
  apply Nat.mod_eq_of_lt
  have lim : 2^w + 2^w ≤ 2^(w+w) := by
    rw [← Nat.mul_two, ← Nat.pow_succ]; exact Nat.pow_le_pow_right (by decide) (by omega)
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add (Nat.mod_lt _ (Nat.pow_pos (by decide)))
    (Nat.mod_lt _ (Nat.pow_pos (by decide)))) lim

def total (x : Nat) : Nat → Nat → Nat
  | 0, _ => x
  | k+1, n => layer (total x k (n+1)) (2^k) n

theorem total_spec (x k n i : Nat) (hi : i < 2^n) :
    chunk (total x k n) (2^k) i =
      ((List.range' (i*2^k) (2^k)).filter x.testBit).length := by
  induction k generalizing n i with
  | zero =>
    have h := Nat.mod_lt (x / 2^i) (show 0 < 2 by decide)
    simp [total, chunk, List.filter_cons, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
    split <;> simp <;> omega
  | succ k ih =>
    rw [total, Nat.pow_succ, Nat.mul_two, layer_spec _ _ _ _ (Nat.pow_pos (by decide)) hi,
      ih (n+1) (i+i) (by rw [Nat.pow_succ]; omega),
      ih (n+1) (i+i+1) (by rw [Nat.pow_succ]; omega), Nat.succ_mul, Nat.add_mul,
      Nat.mul_add, ← List.range'_append_1, List.filter_append, List.length_append]

def pop (x : Nat) := total x 22 0 &&& low (2^22)
theorem pop_spec_aux (x n : Nat) :
    total x n 0 &&& low (2^n) = ((List.range (2^n)).filter x.testBit).length := by
  have eq := total_spec x n 0 0 (by decide)
  simp only [chunk, Nat.zero_mul, Nat.shiftRight_zero, List.range'_eq_map_range,
    Nat.zero_add, List.map_id_fun', id_eq] at eq
  rw [← eq]
  apply Nat.eq_of_testBit_eq
  intro i
  simp [Nat.testBit_and,Nat.testBit_mod_two_pow,Bool.and_comm]

theorem pop_spec (x : Nat) :
    pop x = ((List.range (2^22)).filter x.testBit).length := pop_spec_aux x 22

end Chess.HomePawns.Bits
