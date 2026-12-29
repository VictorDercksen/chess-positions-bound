/-!
# Sets of placements as numbers

At most five labelled men stand on the 16 cells of a 4x4 window. A placement is a number with
one digit in base 16 for each man, and a set of placements is a number with one bit for each
placement. A step of a man is a shift, so the kernel can compute the closure of a set quickly.
-/

namespace Chess.WonRegion

/-- `f n`, but the kernel first computes the numeral `n`. -/
noncomputable def force {α : Type} (n : Nat) (f : Nat → α) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun k _ => f (Nat.succ k)) n

theorem force_eq {α : Type} (n : Nat) (f : Nat → α) : force n f = f n := by cases n <;> rfl

/-- `R` is repeated `2 ^ k` times with period `w`. -/
noncomputable def dbl (k : Nat) : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun R _ => R)
    (fun _ ih R w => force (Nat.mul w 2) fun w' => ih (Nat.lor R (Nat.shiftLeft R w)) w') k

noncomputable def blk (w m k : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun s ih =>
    bif Nat.testBit m s then Nat.lor ih (Nat.shiftLeft (Nat.sub (Nat.pow 2 w) 1) (Nat.mul s w))
    else ih) k

/-- The numbers with `n` digits whose digit `i` lies in the set `m`. -/
noncomputable def pat (n i m : Nat) : Nat :=
  force (Nat.pow 16 i) fun w => dbl (4 * (n - i - 1)) (blk w m 16) (Nat.mul w 16)

/-- The digits `i` and `j` are equal (and less than `k`). -/
noncomputable def same (n i j k : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun s ih =>
    Nat.lor ih (Nat.land (pat n i (Nat.pow 2 s)) (pat n j (Nat.pow 2 s)))) k

noncomputable def diffs (n i k V : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) V
    (fun j ih => Nat.xor ih (Nat.land ih (same n i j 16))) k

/-- The placements in `V` with digit `i + k` in the set `a_k` and different from all digits
before it. -/
noncomputable def vgo (n : Nat) (a : List Nat) : Nat → Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat → Nat) (fun _ V => V)
    (fun m _ ih i V => ih (Nat.succ i) (diffs n i i (Nat.land V (pat n i m)))) a

noncomputable def valid (a : List Nat) (n : Nat) : Nat :=
  vgo n a 0 (Nat.sub (Nat.pow 2 (Nat.pow 16 n)) 1)

/-- The steps of a man: cells where the step is possible, difference of the cells, direction. -/
def mvs : Nat → List (Nat × Nat × Bool)
  | 0 => [(0x7777,1,true),(0xeeee,1,false),(0x0fff,4,true),(0xfff0,4,false)]
  | 1 => [(0x0077,9,true),(0xee00,9,false),(0x00ee,7,true),(0x7700,7,false),
      (0x0333,6,true),(0xccc0,6,false),(0x0ccc,2,true),(0x3330,2,false)]
  | _ => [(0x0777,5,true),(0xeee0,5,false),(0x0eee,3,true),(0x7770,3,false)]

noncomputable def stepL (n i S : Nat) (l : List (Nat × Nat × Bool)) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun p _ ih =>
    Nat.lor ih (bif p.2.2 then
        Nat.shiftLeft (Nat.land S (pat n i p.1)) (Nat.mul p.2.1 (Nat.pow 16 i))
      else Nat.shiftRight (Nat.land S (pat n i p.1)) (Nat.mul p.2.1 (Nat.pow 16 i)))) l

noncomputable def sweep (n V : Nat) (ts : List Nat) : Nat → Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat → Nat) (fun _ S => S)
    (fun t _ ih i S => ih (Nat.succ i) (Nat.lor S (Nat.land V (stepL n i S (mvs t))))) ts

noncomputable def run (n V : Nat) (ts : List Nat) (k : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun S => S) (fun _ ih S => ih (sweep n V ts 0 S)) k

noncomputable def seedN (n : Nat) (l : List (List Nat)) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun ms _ ih => Nat.lor ih (valid ms n)) l

/-- The cells that a man of type `t` can use: bishops keep the colour of the cell. -/
def dom : Nat → Nat
  | 2 => 0xa5a5
  | 3 => 0x5a5a
  | _ => 0xffff

/-- The free men of the types `ts` stand on cells of the set `av`. All their placements are
reached from the seeds by at most `k` sweeps. -/
noncomputable def chk (ts : List Nat) (av : Nat) (seeds : List (List Nat)) (k : Nat) : Bool :=
  (Nat.blt av 65536 && seeds.all fun ms => Nat.beq ms.length ts.length) &&
  force ts.length fun n =>
    force (valid (ts.map fun t => Nat.land (dom t) av) n) fun V =>
      Nat.beq (run n V ts k (Nat.land V (seedN n seeds))) V

/-! ## Meaning of the bits -/

/-- Digit `i` of `x`. -/
def dg (x i : Nat) : Nat := x / 16 ^ i % 16

theorem dbl_succ (k R w : Nat) : dbl (k + 1) R w = dbl k (R ||| R <<< w) (w * 2) := by
  show force (Nat.mul w 2) (fun w' => dbl k (Nat.lor R (Nat.shiftLeft R w)) w') = _
  rw [force_eq]; rfl

theorem dbl_bit {g : Nat → Bool} {p : Nat} (hg : ∀ y, g (y + p) = g y) :
    ∀ (k R t : Nat), (∀ y, R.testBit y = (decide (y < p * t) && g y)) →
      ∀ y, (dbl k R (p * t)).testBit y = (decide (y < p * (t * 2 ^ k)) && g y)
  | 0, R, t, h, y => by show R.testBit y = _; simpa using h y
  | k + 1, R, t, h, y => by
    have hg' : ∀ t y, g (y + p * t) = g y := by
      intro t
      induction t with
      | zero => intro y; simp
      | succ t ih => intro y; rw [Nat.mul_succ, ← Nat.add_assoc, hg, ih]
    rw [dbl_succ, Nat.mul_assoc, dbl_bit hg k _ (t * 2)]
    · rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm 2]
    · intro y
      rw [Nat.testBit_or, Nat.testBit_shiftLeft, h y, h (y - p * t)]
      by_cases h1 : y < p * t
      · have h2 : y < p * (t * 2) := by rw [← Nat.mul_assoc]; omega
        have h3 : ¬ y ≥ p * t := by omega
        simp [h1, h2, h3]
      · have h3 : y ≥ p * t := by omega
        have e := hg' t (y - p * t)
        rw [Nat.sub_add_cancel h3] at e
        have h4 : (y - p * t < p * t) ↔ y < p * (t * 2) := by rw [← Nat.mul_assoc]; omega
        simp [h1, h3, h4, e]

theorem blk_bit (w m : Nat) (hw : 0 < w) : ∀ (k y : Nat),
    (blk w m k).testBit y = (decide (y < w * k) && m.testBit (y / w))
  | 0, y => by show (0 : Nat).testBit y = _; simp
  | k + 1, y => by
    have e : blk w m (k + 1) = bif m.testBit k then blk w m k ||| (2 ^ w - 1) <<< (k * w)
      else blk w m k := rfl
    have key : (y < w * (k + 1)) ↔ (y < w * k ∨ y / w = k) := by
      rw [Nat.mul_succ]
      constructor
      · intro h
        by_cases h1 : y < w * k
        · exact .inl h1
        · right
          rw [Nat.div_eq_iff hw]
          rw [Nat.mul_comm w k] at h1 h
          have : (k + 1) * w = k * w + w := by rw [Nat.succ_mul]
          omega
      · rintro (h | h)
        · omega
        · have := Nat.lt_mul_div_succ y hw
          rw [h, Nat.mul_succ] at this; exact this
    rw [e]
    cases hm : m.testBit k with
    | false =>
      simp only [Bool.cond_false]
      rw [blk_bit w m hw k y]
      by_cases h1 : y < w * k
      · simp [h1, key.mpr (.inl h1)]
      · by_cases h2 : y / w = k
        · simp [h1, h2, hm]
        · simp [h1, mt key.mp (by simp [h1, h2])]
    | true =>
      simp only [Bool.cond_true]
      rw [Nat.testBit_or, blk_bit w m hw k y, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
      by_cases h2 : y / w = k
      · have h3 := key.mpr (.inr h2)
        have h4 : k * w ≤ y := by rw [← h2]; exact Nat.div_mul_le_self y w
        have h5 : y - k * w < w := by
          have := Nat.lt_mul_div_succ y hw
          rw [h2, Nat.mul_succ, Nat.mul_comm] at this; omega
        simp [h3, h2, hm, h4, h5]
      · have h6 : ¬ (k * w ≤ y ∧ y - k * w < w) := by
          rintro ⟨a, b⟩
          apply h2
          rw [Nat.div_eq_iff hw]
          have : (k + 1) * w = k * w + w := by rw [Nat.succ_mul]
          omega
        by_cases h1 : y < w * k
        · simp [h1, key.mpr (.inl h1)]
          intro a b; exact absurd ⟨a, b⟩ h6
        · simp [h1, mt key.mp (by simp [h1, h2])]
          intro a; have := fun b => h6 ⟨a, b⟩; omega

theorem pat_bit {n i : Nat} (hi : i < n) (m x : Nat) :
    (pat n i m).testBit x = (decide (x < 16 ^ n) && m.testBit (dg x i)) := by
  have hw : 0 < 16 ^ i := Nat.pow_pos (by decide)
  have e : pat n i m = dbl (4 * (n - i - 1)) (blk (16 ^ i) m 16) (16 ^ i * 16 * 1) := by
    show force (Nat.pow 16 i) _ = _
    rw [force_eq, Nat.mul_one]; rfl
  rw [e, dbl_bit (g := fun y => m.testBit (y / 16 ^ i % 16)) (p := 16 ^ i * 16)]
  · have : 16 ^ i * 16 * (1 * 2 ^ (4 * (n - i - 1))) = 16 ^ n := by
      rw [Nat.one_mul, Nat.pow_mul]
      show 16 ^ i * 16 * 16 ^ (n - i - 1) = 16 ^ n
      rw [← Nat.pow_succ, ← Nat.pow_add]
      congr 1; omega
    rw [this]; rfl
  · intro y
    show m.testBit _ = m.testBit _
    congr 1
    rw [Nat.add_mul_div_left _ _ hw, Nat.add_mod_right]
  · intro y
    rw [blk_bit _ _ hw, Nat.mul_one]
    by_cases h : y < 16 ^ i * 16
    · have : y / 16 ^ i < 16 := Nat.div_lt_of_lt_mul h
      simp [h, Nat.mod_eq_of_lt this]
    · simp [h]

theorem dg_lt (x i : Nat) : dg x i < 16 := Nat.mod_lt _ (by decide)

theorem same_bit {n i j : Nat} (hi : i < n) (hj : j < n) (x : Nat) : ∀ k,
    (same n i j k).testBit x = (decide (x < 16 ^ n) && decide (dg x i = dg x j ∧ dg x i < k))
  | 0 => by show (0 : Nat).testBit x = _; simp
  | k + 1 => by
    have e : same n i j (k + 1) = same n i j k ||| (pat n i (2 ^ k) &&& pat n j (2 ^ k)) := rfl
    rw [e, Nat.testBit_or, Nat.testBit_and, same_bit hi hj x k, pat_bit hi, pat_bit hj,
      Nat.testBit_two_pow, Nat.testBit_two_pow]
    by_cases h : x < 16 ^ n
    · simp only [h, decide_true, Bool.true_and]
      rw [Bool.eq_iff_iff]
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      omega
    · simp [h]

theorem diffs_bit {n i : Nat} (hi : i < n) (V x : Nat) (hV : V.testBit x = true → x < 16 ^ n) :
    ∀ k, k ≤ i → ((diffs n i k V).testBit x = true ↔
      V.testBit x = true ∧ ∀ j, j < k → dg x j ≠ dg x i)
  | 0, _ => by show V.testBit x = true ↔ _; simp
  | k + 1, hk => by
    have e : diffs n i (k + 1) V = diffs n i k V ^^^ (diffs n i k V &&& same n i k 16) := rfl
    have ih := diffs_bit hi V x hV k (by omega)
    rw [e, Nat.testBit_xor, Nat.testBit_and, same_bit hi (by omega)]
    have h16 := dg_lt x i
    constructor
    · intro h
      cases hd : (diffs n i k V).testBit x with
      | false => simp [hd] at h
      | true =>
        have h1 := ih.mp hd
        have hx := hV h1.1
        simp only [hd, hx, decide_true, Bool.true_and, Bool.true_xor, Bool.not_eq_true',
          decide_eq_false_iff_not] at h
        refine ⟨h1.1, fun j hj => ?_⟩
        by_cases hjk : j = k
        · subst hjk; intro e; exact h ⟨e.symm, h16⟩
        · exact h1.2 j (by omega)
    · rintro ⟨h1, h2⟩
      have hd := ih.mpr ⟨h1, fun j hj => h2 j (by omega)⟩
      have h3 := h2 k (by omega)
      have h4 : ¬ (dg x i = dg x k ∧ dg x i < 16) := fun h => h3 h.1.symm
      simp [hd, hV h1, h4]

/-- The digits lie in the sets of the list and are different. -/
def Sat (ms : List Nat) (p : Nat → Nat) : Prop :=
  ∀ i, i < ms.length → (ms.getD i 0).testBit (p i) = true ∧ ∀ j, j < i → p j ≠ p i

theorem vgo_bit {n : Nat} (x : Nat) : ∀ (a : List Nat) (i V : Nat), i + a.length ≤ n →
    (V.testBit x = true → x < 16 ^ n) → ((vgo n a i V).testBit x = true ↔
      V.testBit x = true ∧ ∀ k, k < a.length →
        (a.getD k 0).testBit (dg x (i + k)) = true ∧ ∀ j, j < i + k → dg x j ≠ dg x (i + k))
  | [], i, V, _, _ => by simp [vgo]
  | m :: a, i, V, hi, hV => by
    simp only [List.length_cons] at hi
    have e : vgo n (m :: a) i V = vgo n a (i + 1) (diffs n i i (V &&& pat n i m)) := rfl
    have hV' : (V &&& pat n i m).testBit x = true → x < 16 ^ n := by
      intro h; rw [Nat.testBit_and, Bool.and_eq_true] at h; exact hV h.1
    have hd := diffs_bit (by omega) (V &&& pat n i m) x hV' i (Nat.le_refl i)
    rw [e, vgo_bit x a (i + 1) _ (by omega) (fun h => hV' (hd.mp h).1), hd, Nat.testBit_and,
      Bool.and_eq_true, pat_bit (by omega)]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      refine ⟨h1, fun k hk => ?_⟩
      cases k with
      | zero =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
        exact ⟨by simpa using h2.2, fun j hj => h3 j hj⟩
      | succ k =>
        have := h4 k (by simp only [List.length_cons] at hk; omega)
        rw [show i + (k + 1) = i + 1 + k by omega]
        simpa using this
    · rintro ⟨h1, h2⟩
      refine ⟨⟨⟨h1, ?_⟩, ?_⟩, ?_⟩
      · have := (h2 0 (by simp)).1
        simp only [Nat.add_zero, List.getD_cons_zero] at this
        simp [hV h1, this]
      · intro j hj; exact (h2 0 (by simp)).2 j hj
      · intro k hk
        have := h2 (k + 1) (by simp only [List.length_cons]; omega)
        rw [show i + (k + 1) = i + 1 + k by omega] at this
        simpa using this

theorem valid_bit {n : Nat} {a : List Nat} (hn : a.length = n) (x : Nat) :
    (valid a n).testBit x = true ↔ x < 16 ^ n ∧ Sat a (dg x) := by
  have e : valid a n = vgo n a 0 (2 ^ (16 ^ n) - 1) := rfl
  rw [e, vgo_bit x a 0 _ (by omega) (by rw [Nat.testBit_two_pow_sub_one]; simp),
    Nat.testBit_two_pow_sub_one]
  simp only [decide_eq_true_eq, Nat.zero_add]
  rfl

theorem seedN_bit {n x : Nat} : ∀ {l : List (List Nat)}, (∀ ms ∈ l, ms.length = n) →
    (seedN n l).testBit x = true → ∃ ms ∈ l, Sat ms (dg x)
  | [], _, h => by simp [seedN] at h
  | ms :: l, hl, h => by
    have e : seedN n (ms :: l) = seedN n l ||| valid ms n := rfl
    rw [e, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨ms', h1, h2⟩ := seedN_bit (fun ms h => hl ms (by simp [h])) h
      exact ⟨ms', by simp [h1], h2⟩
    · exact ⟨ms, by simp, ((valid_bit (hl ms (by simp)) x).mp h).2⟩

/-- A man of type `t` can make a step from cell `a` to cell `a'`. -/
def stp (t a a' : Nat) : Bool :=
  (mvs t).any fun p => p.1.testBit a && (if p.2.2 then a' == a + p.2.1 else a == a' + p.2.1)

theorem stepL_bit {n i S x : Nat} (hi : i < n) : ∀ {l : List (Nat × Nat × Bool)},
    (stepL n i S l).testBit x = true → ∃ q ∈ l, ∃ y, S.testBit y = true ∧ y < 16 ^ n ∧
      q.1.testBit (dg y i) = true ∧
      (if q.2.2 then x = y + q.2.1 * 16 ^ i else y = x + q.2.1 * 16 ^ i)
  | [], h => by simp [stepL] at h
  | q :: l, h => by
    have e : stepL n i S (q :: l) = stepL n i S l ||| (bif q.2.2 then
        (S &&& pat n i q.1) <<< (q.2.1 * 16 ^ i) else (S &&& pat n i q.1) >>> (q.2.1 * 16 ^ i)) :=
      rfl
    rw [e, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨q', h1, h2⟩ := stepL_bit hi h
      exact ⟨q', by simp [h1], h2⟩
    · refine ⟨q, by simp, ?_⟩
      cases hq : q.2.2 with
      | true =>
        rw [hq] at h
        simp only [Bool.cond_true, Nat.testBit_shiftLeft, Nat.testBit_and, pat_bit hi,
          Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨h1, h2, h3, h4⟩ := h
        exact ⟨_, h2, h3, h4, by simp; omega⟩
      | false =>
        rw [hq] at h
        simp only [Bool.cond_false, Nat.testBit_shiftRight, Nat.testBit_and, pat_bit hi,
          Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨h2, h3, h4⟩ := h
        exact ⟨_, h2, h3, h4, by simp; omega⟩

theorem dg_add {x k i : Nat} (h : dg x i + k < 16) (j : Nat) :
    dg (x + k * 16 ^ i) j = if j = i then dg x i + k else dg x j := by
  have hw : 0 < 16 ^ i := Nat.pow_pos (by decide)
  split
  · subst_vars
    simp only [dg] at h ⊢
    rw [Nat.add_mul_div_right _ _ hw]; omega
  · rename_i hne
    simp only [dg]
    rcases Nat.lt_or_gt_of_ne hne with hj | hj
    · obtain ⟨d, rfl⟩ : ∃ d, i = j + 1 + d := ⟨i - (j + 1), by omega⟩
      have hj' : 0 < 16 ^ j := Nat.pow_pos (by decide)
      have : k * 16 ^ (j + 1 + d) = (k * 16 ^ d * 16) * 16 ^ j := by
        rw [Nat.pow_add, Nat.pow_succ]; ac_rfl
      rw [this, Nat.add_mul_div_right _ _ hj', Nat.add_mul_mod_self_right]
    · obtain ⟨d, rfl⟩ : ∃ d, j = i + 1 + d := ⟨j - (i + 1), by omega⟩
      have : ∀ y, y / 16 ^ (i + 1 + d) = y / 16 ^ i / 16 / 16 ^ d := by
        intro y
        rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.pow_add, Nat.pow_succ,
          Nat.mul_assoc]
      rw [this, this x, Nat.add_mul_div_right _ _ hw]
      simp only [dg] at h
      have : (x / 16 ^ i + k) / 16 = x / 16 ^ i / 16 := by omega
      rw [this]

def upd (p : Nat → Nat) (i a : Nat) : Nat → Nat := fun j => if j = i then a else p j

theorem mvs_cell : ∀ t, ∀ q ∈ mvs t, ∀ a, a < 16 → q.1.testBit a = true →
    (if q.2.2 then a + q.2.1 < 16 else q.2.1 ≤ a) := by
  have : ∀ t, t < 3 → ∀ q ∈ mvs t, ∀ a, a < 16 → q.1.testBit a = true →
    (if q.2.2 then a + q.2.1 < 16 else q.2.1 ≤ a) := by decide +kernel
  intro t
  match t with
  | 0 => exact this 0 (by decide)
  | 1 => exact this 1 (by decide)
  | n + 2 => exact this 2 (by decide)

/-- One step in the numbers is one step of a man. -/
theorem step_dg {t i x y : Nat} {q : Nat × Nat × Bool} (hq : q ∈ mvs t)
    (h1 : q.1.testBit (dg y i) = true)
    (h2 : if q.2.2 then x = y + q.2.1 * 16 ^ i else y = x + q.2.1 * 16 ^ i) :
    stp t (dg y i) (dg x i) = true ∧ ∀ j, dg x j = upd (dg y) i (dg x i) j := by
  have h3 := mvs_cell t q hq _ (dg_lt y i) h1
  cases hu : q.2.2 with
  | true =>
    simp only [hu, ite_true] at h2 h3
    have h4 := dg_add h3
    rw [← h2] at h4
    refine ⟨?_, fun j => ?_⟩
    · simp only [stp, List.any_eq_true]
      exact ⟨q, hq, by rw [h1, hu]; simp [h4 i]⟩
    · simp only [upd]; split
      · subst_vars; rfl
      · rename_i h; rw [h4 j]; simp [h]
  | false =>
    simp only [hu, Bool.false_eq_true, ite_false] at h2 h3
    have hx : dg x i + q.2.1 < 16 := by
      -- the digit of `y` is at least the difference
      have hw : 0 < 16 ^ i := Nat.pow_pos (by decide)
      have e : y / 16 ^ i = x / 16 ^ i + q.2.1 := by rw [h2, Nat.add_mul_div_right _ _ hw]
      simp only [dg] at h3 ⊢
      rw [e] at h3
      omega
    have h4 := dg_add hx
    rw [← h2] at h4
    refine ⟨?_, fun j => ?_⟩
    · simp only [stp, List.any_eq_true]
      exact ⟨q, hq, by rw [h1, hu]; simp [h4 i]⟩
    · simp only [upd]; split
      · subst_vars; rfl
      · rename_i h; rw [h4 j]; simp [h]

theorem sweep_bit {n V : Nat} {J : Nat → Prop} {ts0 : List Nat}
    (step : ∀ i x y, i < ts0.length → J y → V.testBit x = true →
      stp (ts0.getD i 0) (dg y i) (dg x i) = true →
      (∀ j, dg x j = upd (dg y) i (dg x i) j) → J x) (hn : ts0.length = n) :
    ∀ (ts : List Nat) (i S : Nat), (∀ k, k < ts.length → ts0.getD (i + k) 0 = ts.getD k 0) →
      i + ts.length = n → (∀ x, S.testBit x = true → J x) →
      ∀ x, (sweep n V ts i S).testBit x = true → J x
  | [], _, _, _, _, h, x, hx => h x hx
  | t :: ts, i, S, ht, hi, h, x, hx => by
    simp only [List.length_cons] at hi
    have e : sweep n V (t :: ts) i S = sweep n V ts (i + 1) (S ||| (V &&& stepL n i S (mvs t))) :=
      rfl
    rw [e] at hx
    refine sweep_bit step hn ts (i + 1) _ (fun k hk => ?_) (by omega) (fun y hy => ?_) x hx
    · have := ht (k + 1) (by simp only [List.length_cons]; omega)
      rw [show i + 1 + k = i + (k + 1) by omega, this]; simp
    · rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_and, Bool.and_eq_true] at hy
      rcases hy with hy | ⟨hy, hs⟩
      · exact h y hy
      · obtain ⟨q, hq, z, h1, -, h2, h3⟩ := stepL_bit (by omega) hs
        have h4 := step_dg hq h2 h3
        have ht0 := ht 0 (by simp)
        simp only [Nat.add_zero, List.getD_cons_zero] at ht0
        exact step i y z (by omega) (h z h1) hy (by rw [ht0]; exact h4.1) h4.2

theorem run_bit {n V : Nat} {J : Nat → Prop} {ts : List Nat}
    (step : ∀ i x y, i < ts.length → J y → V.testBit x = true →
      stp (ts.getD i 0) (dg y i) (dg x i) = true →
      (∀ j, dg x j = upd (dg y) i (dg x i) j) → J x) (hn : ts.length = n) :
    ∀ (k S : Nat), (∀ x, S.testBit x = true → J x) →
      ∀ x, (run n V ts k S).testBit x = true → J x
  | 0, _, h, x, hx => h x hx
  | k + 1, S, h, x, hx =>
    run_bit step hn k (sweep n V ts 0 S)
      (sweep_bit step hn ts 0 S (fun k _ => by simp) (by omega) h) x hx

/-- The number with given digits. -/
theorem exists_num (p : Nat → Nat) (hp : ∀ i, p i < 16) : ∀ n, ∃ x, x < 16 ^ n ∧
    ∀ i, i < n → dg x i = p i
  | 0 => ⟨0, by simp, fun i hi => by omega⟩
  | n + 1 => by
    obtain ⟨x, h1, h2⟩ := exists_num p hp n
    have hn := hp n
    have h0 : dg x n = 0 := by simp [dg, Nat.div_eq_of_lt h1]
    have h3 := fun j => dg_add (x := x) (k := p n) (i := n) (by omega) j
    refine ⟨x + p n * 16 ^ n, ?_, fun i hi => ?_⟩
    · rw [Nat.pow_succ]
      have : (p n + 1) * 16 ^ n ≤ 16 * 16 ^ n := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.succ_mul] at this
      omega
    · rw [h3 i]
      split
      · subst_vars; omega
      · exact h2 i (by omega)

def masks (ts : List Nat) (av : Nat) : List Nat := ts.map fun t => dom t &&& av

/-- What a successful check proves: a property that holds for the seeds and is kept by the steps
of the men holds for all placements. -/
theorem chk_sound {ts : List Nat} {av : Nat} {seeds : List (List Nat)} {k : Nat}
    (h : chk ts av seeds k = true) (I : (Nat → Nat) → Prop)
    (ext : ∀ p q, (∀ i, i < ts.length → p i = q i) → I p → I q)
    (seed : ∀ ms ∈ seeds, ∀ p, Sat (masks ts av) p → Sat ms p → I p)
    (step : ∀ p i a, i < ts.length → Sat (masks ts av) p → Sat (masks ts av) (upd p i a) →
      stp (ts.getD i 0) (p i) a = true → I p → I (upd p i a)) :
    ∀ p, Sat (masks ts av) p → I p := by
  simp only [chk, force_eq, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨hav, hl⟩, hr⟩ := h
  have hav : av < 65536 := Nat.blt_eq.mp hav
  have hl : ∀ ms ∈ seeds, ms.length = ts.length := fun ms hm => Nat.eq_of_beq_eq_true (hl ms hm)
  have hr := Nat.eq_of_beq_eq_true hr
  have hm : (masks ts av).length = ts.length := by simp [masks]
  have hV := valid_bit hm
  generalize hVd : valid (masks ts av) ts.length = V at hV
  have hr : run ts.length V ts k (V &&& seedN ts.length seeds) = V := by
    rw [← hVd]; exact hr
  have key : ∀ x, V.testBit x = true → (Sat (masks ts av) (dg x) ∧ I (dg x)) := by
    intro x hx
    rw [← hr] at hx
    refine run_bit (J := fun x => Sat (masks ts av) (dg x) ∧ I (dg x)) ?_ rfl k _ ?_ x hx
    · intro i x y hi hy hx hs he
      have hx' := ((hV x).mp hx).2
      refine ⟨hx', ?_⟩
      have e : dg x = upd (dg y) i (dg x i) := funext he
      rw [e] at hx' ⊢
      exact step (dg y) i _ hi hy.1 hx' hs hy.2
    · intro x hx
      rw [Nat.testBit_and, Bool.and_eq_true] at hx
      have h1 := ((hV x).mp hx.1).2
      obtain ⟨ms, h2, h3⟩ := seedN_bit hl hx.2
      exact ⟨h1, seed ms h2 _ h1 h3⟩
  intro p hp
  have hp16 : ∀ i, i < ts.length → p i < 16 := by
    intro i hi
    have := (hp i (by rw [hm]; exact hi)).1
    have e : (masks ts av).getD i 0 = dom (ts.getD i 0) &&& av := by
      simp [masks, List.getD_eq_getElem?_getD, hi]
    rw [e, Nat.testBit_and, Bool.and_eq_true] at this
    have h1 := Nat.testBit_lt_two_pow (x := av) (i := p i)
    by_cases h2 : p i < 16
    · exact h2
    · have h3 : 2 ^ 16 ≤ 2 ^ p i := Nat.pow_le_pow_right (by decide) (by omega)
      rw [h1 (by omega)] at this
      cases this.2
  obtain ⟨x, h1, h2⟩ := exists_num (fun i => if i < ts.length then p i else 0)
    (fun i => by split; exact hp16 i (by assumption); decide) ts.length
  have h3 : ∀ i, i < ts.length → dg x i = p i := fun i hi => by rw [h2 i hi]; simp [hi]
  refine ext (dg x) p h3 (key x ((hV x).mpr ⟨h1, fun i hi => ?_⟩)).2
  have hi' : i < ts.length := by rw [← hm]; exact hi
  rw [h3 i hi']
  exact ⟨(hp i hi).1, fun j hj => by rw [h3 j (by omega)]; exact (hp i hi).2 j hj⟩

end Chess.WonRegion
