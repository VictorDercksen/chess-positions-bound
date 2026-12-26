import ChessBound.CountPat
/-!
# Fast evaluation of the material sums

The double sums over both sides' material are turned into a few products of packed numbers.
-/

namespace Chess.Count

set_option exponentiation.threshold 1000

/-! ## Binomial coefficients by one division -/

theorem S_pi_bits (n : Nat) (φ : Nat → Nat) :
    S (pi (List.replicate n [0, 1])) (fun u => φ (S u (fun x => x))) = bin n φ := by
  induction n generalizing φ with
  | zero => simp [bin]
  | succ n ih =>
    have h1 := ih φ
    have h2 := ih (fun i => φ (1 + i))
    rw [List.replicate_succ, S_pi_cons]
    simp only [S_cons, S_nil, Nat.zero_add, Nat.add_zero, bin]
    rw [h1, h2, Nat.add_comm]
    simp only [Nat.add_comm 1]

theorem bin_delta (n k : Nat) : bin n (fun i => if i = k then 1 else 0) = ch n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [bin]
  | succ n ih =>
    rw [bin, ih]
    cases k with
    | zero =>
      have : bin n (fun i => if i + 1 = 0 then 1 else 0) = 0 := by
        rw [bin_eq]; apply S_eq_zero; intro i _; simp
      rw [this]; simp
    | succ k =>
      have := ih k
      simp only [Nat.add_right_cancel_iff, this, ch_succ]

theorem bin_pow (B n : Nat) : bin n (fun i => 1 * B ^ i) = (B + 1) ^ n := by
  induction n with
  | zero => simp [bin]
  | succ n ih =>
    have : bin n (fun i => 1 * B ^ (i + 1)) = B * bin n (fun i => 1 * B ^ i) := by
      rw [bin_eq, bin_eq, ← S_mul_left]; apply S_congr; intro i _
      rw [Nat.pow_succ]; ac_rfl
    rw [bin, this, ih, Nat.pow_succ, Nat.mul_add, Nat.mul_one, Nat.mul_comm]

/-- Binomial coefficients for `n < 64`, computed with big number arithmetic. -/
def chF (n k : Nat) : Nat := (2 ^ 64 + 1) ^ n / (2 ^ 64) ^ k % 2 ^ 64

theorem chF_eq {n : Nat} (h : n < 64) (k : Nat) : chF n k = ch n k := by
  unfold chF
  rw [← bin_pow, ← S_pi_bits, S_digit _ (fun _ => 1) _ _ _ ?_,
    S_pi_bits n (fun i => if i = k then 1 else 0), bin_delta]
  rw [S_pi_one, List.map_replicate]
  have : ∀ n, prodL (List.replicate n ([0, 1] : List Nat).length) = 2 ^ n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ, Nat.pow_succ, ← ih, Nat.mul_comm]; rfl
  rw [this]
  exact Nat.pow_lt_pow_right (by decide) h

/-! ## Packed table of one side's material -/

def Kap.wF (N : Nat) (x : Kap) : Nat :=
  (if x.s = 0 then chF N x.b - (if x.b < 2 then 0 else chF (N / 2) x.b + chF (N - N / 2) x.b)
    else if x.b < 2 then 0 else chF (N / 2) x.b + chF (N - N / 2) x.b) *
  (chF (N - x.b) x.q * (chF (N - x.b - x.q) x.r * chF (N - x.b - x.q - x.r) x.n))

theorem Kap.wF_eq {N : Nat} (h : N < 64) (x : Kap) : x.wF N = x.w N := by
  unfold Kap.wF Kap.w bw mono bal
  rw [chF_eq h, chF_eq (show N / 2 < 64 by omega), chF_eq (show N - N / 2 < 64 by omega),
    chF_eq (show N - x.b < 64 by omega), chF_eq (show N - x.b - x.q < 64 by omega),
    chF_eq (show N - x.b - x.q - x.r < 64 by omega)]

def B1 : Nat := 2 ^ 160

/-- Table entry: all values `A N j`, `j < 144`, packed in base `B1`. -/
def WN (N : Nat) : Nat := S kapL fun x => x.wF N * B1 ^ x.key

/-- Validity of a table of packed values for all `N ≤ n`. -/
def tabOK (tab : List Nat) : Prop :=
  ∀ N < tab.length, N < 64 ∧ tab.getD N 0 = WN N ∧ S kapL (fun x => x.wF N) < B1

/-- `A N j` read from a table. -/
def Ad (tab : List Nat) (N j : Nat) : Nat := tab.getD N 0 / B1 ^ j % B1

theorem Ad_eq {tab : List Nat} (ht : tabOK tab) {N : Nat} (hN : N < tab.length) (j : Nat) :
    Ad tab N j = A N j := by
  obtain ⟨h1, h2, h3⟩ := ht N hN
  unfold Ad A WN at *
  rw [h2, S_digit _ _ _ _ _ h3]
  apply S_congr; intro x _; rw [Kap.wF_eq h1]

theorem Ad_lt (tab : List Nat) (N j : Nat) : Ad tab N j < B1 := Nat.mod_lt _ (by decide)

/-! ## The double sum over material as products -/

def B2 : Nat := 2 ^ 340

theorem S_range_mul (n m : Nat) (f : Nat → Nat) :
    S (List.range (n * m)) f = S (List.range m) fun e => S (List.range n) fun k => f (n * e + k) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have aux : ∀ p q, S (List.range (p + q)) f =
        S (List.range p) f + S (List.range q) (fun k => f (p + k)) := by
      intro p q
      induction q with
      | zero => simp
      | succ q ih => rw [← Nat.add_assoc, S_range_succ, ih, S_range_succ]; omega
    rw [Nat.mul_succ, aux, ih, S_range_succ]

/-- One side with `k` men and at most `8 - a` promotions, packed by men plus promotions. -/
def PU (tab : List Nat) (N a k : Nat) : Nat :=
  S (List.range (9 - a)) fun e => Ad tab N (16 * e + k) * B2 ^ (k + e)

/-- One side with any number of men and at most `8 - b` promotions. -/
def PV (tab : List Nat) (N b : Nat) : Nat := S (List.range 16) fun k => PU tab N b k

/-- Both sides. -/
def PP (tab : List Nat) (N a b : Nat) : Nat :=
  S (List.range 16) fun k => PU tab N a k * PV tab (N - k) b

theorem PU_eq (tab : List Nat) (N a k : Nat) (ha : a ≤ 8) : PU tab N a k =
    S (List.range 9) fun e => if a + e ≤ 8 then Ad tab N (16 * e + k) * B2 ^ (k + e) else 0 := by
  unfold PU
  have : ∀ n, n ≤ 9 - a → S (List.range n) (fun e => Ad tab N (16 * e + k) * B2 ^ (k + e)) =
      S (List.range n) fun e => if a + e ≤ 8 then Ad tab N (16 * e + k) * B2 ^ (k + e) else 0 := by
    intro n hn
    apply S_congr; intro e he
    rw [List.mem_range] at he
    rw [ite_eq_left (by omega)]
  rw [this _ (Nat.le_refl _)]
  apply Nat.le_antisymm
  · exact S_range_mono (by omega) _
  · apply S_range_le; intro e he; exact ite_eq_right (by omega)

theorem PV_eq (tab : List Nat) (N b : Nat) (hb : b ≤ 8) : PV tab N b =
    S (List.range 144) fun i => if b + i / 16 ≤ 8 then
      Ad tab N i * B2 ^ (i % 16 + i / 16) else 0 := by
  rw [show 144 = 16 * 9 from rfl, S_range_mul, S_comm]
  unfold PV
  apply S_congr; intro k hk
  rw [List.mem_range] at hk
  rw [PU_eq _ _ _ _ hb]
  apply S_congr; intro e _
  rw [show (16 * e + k) / 16 = e by omega, show (16 * e + k) % 16 = k by omega]

theorem PP_eq (tab : List Nat) (N a b : Nat) (ha : a ≤ 8) (hb : b ≤ 8) : PP tab N a b =
    S (List.range 144) fun j => S (List.range 144) fun i =>
      (if a + j / 16 ≤ 8 ∧ b + i / 16 ≤ 8 then Ad tab N j * Ad tab (N - j % 16) i else 0) *
        B2 ^ (j % 16 + j / 16 + (i % 16 + i / 16)) := by
  have h2 : ∀ j, S (List.range 144) (fun i =>
      (if a + j / 16 ≤ 8 ∧ b + i / 16 ≤ 8 then Ad tab N j * Ad tab (N - j % 16) i else 0) *
        B2 ^ (j % 16 + j / 16 + (i % 16 + i / 16))) =
      (if a + j / 16 ≤ 8 then Ad tab N j * B2 ^ (j % 16 + j / 16) else 0) *
        PV tab (N - j % 16) b := by
    intro j
    rw [PV_eq _ _ _ hb, ← S_mul_left]
    apply S_congr; intro i _
    by_cases h1 : a + j / 16 ≤ 8 <;> by_cases h2 : b + i / 16 ≤ 8 <;>
      simp only [h1, h2, and_self, and_true, and_false, ite_true, ite_false, Nat.zero_mul,
        Nat.mul_zero, Nat.pow_add]
    ac_rfl
  simp only [h2]
  rw [show 144 = 16 * 9 from rfl, S_range_mul, S_comm]
  unfold PP
  apply S_congr; intro k hk
  rw [List.mem_range] at hk
  rw [PU_eq _ _ _ _ ha, ← S_mul_right]
  apply S_congr; intro e _
  rw [show (16 * e + k) / 16 = e by omega, show (16 * e + k) % 16 = k by omega]

/-- Weight of the matched pair counts that allow `s` men plus promotions. -/
def HH (c : Nat → Nat) (a b x s : Nat) : Nat :=
  S (List.range 9) fun m => if x + s + 2 * (a + b) ≤ 40 + m then c m else 0

/-- Evaluation of the material sums weighted by the pawn pattern counts `c m`. -/
def matE (tab : List Nat) (c : Nat → Nat) (a b x N : Nat) : Nat :=
  S (List.range 48) fun s => PP tab N a b / B2 ^ s % B2 * HH c a b x s

/-- Pairs of keys of the two sides. -/
def pairs (n : Nat) : List (Nat × Nat) :=
  (List.range n).flatMap fun j => (List.range n).map fun i => (j, i)

theorem S_pairs (n : Nat) (f : Nat × Nat → Nat) :
    S (pairs n) f = S (List.range n) fun j => S (List.range n) fun i => f (j, i) := by
  simp only [pairs, S_flatMap, S_map]

def pw (tab : List Nat) (N a b : Nat) (y : Nat × Nat) : Nat :=
  if a + y.1 / 16 ≤ 8 ∧ b + y.2 / 16 ≤ 8 then Ad tab N y.1 * Ad tab (N - y.1 % 16) y.2 else 0

def pk (y : Nat × Nat) : Nat := y.1 % 16 + y.1 / 16 + (y.2 % 16 + y.2 / 16)

theorem S_const {α : Type u} (l : List α) (c : Nat) : S l (fun _ => c) = l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih => rw [S_cons, ih, List.length_cons, Nat.succ_mul, Nat.add_comm]

theorem pw_lt (tab : List Nat) (N a b : Nat) : S (pairs 144) (pw tab N a b) < B2 := by
  have h1 : S (pairs 144) (pw tab N a b) ≤ S (pairs 144) (fun _ => B1 * B1) := by
    apply S_mono; intro y _
    unfold pw; split
    · exact Nat.mul_le_mul (Nat.le_of_lt (Ad_lt _ _ _)) (Nat.le_of_lt (Ad_lt _ _ _))
    · exact Nat.zero_le _
  refine Nat.lt_of_le_of_lt h1 ?_
  rw [S_pairs, S_const, S_const, List.length_range]
  decide +kernel

theorem matE_eq1 (tab : List Nat) (c : Nat → Nat) (a b x N : Nat) (ha : a ≤ 8) (hb : b ≤ 8) :
    matE tab c a b x N = S (pairs 144) (fun y => pw tab N a b y * HH c a b x (pk y)) := by
  have hPP : PP tab N a b = S (pairs 144) (fun y => pw tab N a b y * B2 ^ pk y) := by
    rw [PP_eq _ _ _ _ ha hb, S_pairs]; rfl
  unfold matE
  rw [S_group (pairs 144) (List.range 48) List.nodup_range pk (pw tab N a b) (HH c a b x)]
  · apply S_congr; intro s _
    rw [hPP, S_digit _ _ _ _ _ (pw_lt tab N a b)]
  · intro y _
    by_cases h : a + y.1 / 16 ≤ 8 ∧ b + y.2 / 16 ≤ 8
    · left; rw [List.mem_range]; unfold pk; omega
    · right; unfold pw; rw [ite_eq_right h, Nat.zero_mul]

set_option linter.unusedSimpArgs false in
theorem matE_term (a b e f x k l m c u v : Nat) :
    c * (u * (v * if matOk a b m x k e l f = true then 1 else 0)) =
      (if a + e ≤ 8 ∧ b + f ≤ 8 then u * v else 0) *
        (if x + (k + e + (l + f)) + 2 * (a + b) ≤ 40 + m then c else 0) := by
  have key : matOk a b m x k e l f = true ↔
      (a + e ≤ 8 ∧ b + f ≤ 8) ∧ x + (k + e + (l + f)) + 2 * (a + b) ≤ 40 + m := by
    simp only [matOk, Bool.and_eq_true, decide_eq_true_eq]; omega
  simp only [key]
  by_cases h1 : a + e ≤ 8 ∧ b + f ≤ 8 <;>
    by_cases h2 : x + (k + e + (l + f)) + 2 * (a + b) ≤ 40 + m <;>
    simp only [h1, h2, and_self, and_true, and_false, ite_true, ite_false, false_and, true_and,
      Nat.mul_zero, Nat.zero_mul, Nat.mul_one]
  rw [Nat.mul_comm]

theorem matE_eq {tab : List Nat} (ht : tabOK tab) (c : Nat → Nat) (a b x N : Nat) (ha : a ≤ 8)
    (hb : b ≤ 8) (hN : N < tab.length) :
    S (List.range 9) (fun m => c m * matSum a b m x N) = matE tab c a b x N := by
  rw [matE_eq1 tab c a b x N ha hb, S_pairs]
  simp only [matSum, ← S_mul_left, HH]
  generalize List.range 144 = R
  generalize List.range 9 = M
  rw [S_comm]
  apply S_congr; intro j _
  rw [S_comm]
  apply S_congr; intro i _
  apply S_congr; intro m _
  have hj : N - j % 16 < tab.length := by omega
  simp only [pw, Ad_eq ht hN, Ad_eq ht hj]
  exact matE_term a b (j / 16) (i / 16) x (j % 16) (i % 16) m (c m) _ _

/-- Evaluation of `patN` from a material table and the pawn pattern counts. -/
def patE (tab : List Nat) (c : Nat → Nat → Nat → Nat) (nf occ kw kb : Nat) : Nat :=
  S (List.range 9) fun a => S (List.range 9) fun b =>
    kingW kw kb (64 - nf - a - b) *
      matE tab (c a b) a b (occ + kw + kb) (64 - nf - a - b - kw - kb)

theorem patE_eq {tab : List Nat} (ht : tabOK tab) (T : Nat) (c : Nat → Nat → Nat → Nat)
    (hc : ∀ a < 9, ∀ b < 9, ∀ m < 9, coefT T a b m = c a b m) (nf occ kw kb : Nat)
    (hN : 64 - nf - kw - kb < tab.length) :
    patN T nf occ kw kb = patE tab c nf occ kw kb := by
  unfold patN patE
  apply S_congr; intro a ha
  apply S_congr; intro b hb
  rw [List.mem_range] at ha hb
  rw [← matE_eq ht (c a b) a b _ _ (by omega) (by omega) (by omega), ← S_mul_left]
  apply S_congr; intro m hm
  rw [List.mem_range] at hm
  rw [hc a ha b hb m hm, Nat.mul_left_comm]

end Chess.Count
