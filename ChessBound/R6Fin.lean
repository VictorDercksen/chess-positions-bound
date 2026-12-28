import ChessBound.R6Rel
/-!
# Forms of the certificate and of the tables used by the generated modules
-/

namespace Chess.R6
open Count R5

/-! ## Trees -/

theorem get_mod {α : Type} {n : Nat} (V : P α n) (t : Nat) : V.get (t % 2 ^ n) = V.get t := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    have h1 : t % 2 ^ (n + 1) % 2 = t % 2 := Nat.mod_mod_of_dvd _ ⟨2 ^ n, by rw [Nat.pow_succ]; omega⟩
    have h2 : t % 2 ^ (n + 1) / 2 = t / 2 % 2 ^ n := by
      rw [Nat.pow_succ, Nat.mul_comm, Nat.mod_mul, Nat.add_mul_div_left _ _ (by decide)]
      have := Nat.mod_lt t (by decide : 0 < 2)
      omega
    show (match Nat.beq (t % 2 ^ (n + 1) % 2) 0 with
      | true => P.get V.1 (t % 2 ^ (n + 1) / 2) | false => P.get V.2 (t % 2 ^ (n + 1) / 2)) =
      match Nat.beq (t % 2) 0 with | true => P.get V.1 (t / 2) | false => P.get V.2 (t / 2)
    rw [h1, h2, ih, ih]

noncomputable section

@[reducible] def mapQ (α β : Type) (f : α → β) (n : Nat) : P α n → P β n :=
  @Nat.rec (fun n => P α n → P β n) (fun a => f a) (fun _ ih p => (ih p.1, ih p.2)) n

theorem mapQ_get {α β : Type} (f : α → β) {n : Nat} (V : P α n) (t : Nat) : P.get (mapQ α β f n V) t = f (V.get t) := by
  have : mapQ α β f n V = P.map f V := by
    induction n with
    | zero => rfl
    | succ n ih => exact Prod.ext (ih V.1) (ih V.2)
  rw [this, P.get_map]

@[reducible] def map2Q (α β γ : Type) (f : α → β → γ) (n : Nat) : P α n → P β n → P γ n :=
  @Nat.rec (fun n => P α n → P β n → P γ n) (fun a b => f a b) (fun _ ih p q => (ih p.1 q.1, ih p.2 q.2)) n

theorem map2Q_get {α β γ : Type} (f : α → β → γ) {n : Nat} (V : P α n) (V' : P β n) (t : Nat) :
    P.get (map2Q α β γ f n V V') t = f (V.get t) (V'.get t) := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    show (match Nat.beq (t % 2) 0 with
      | true => P.get (map2Q α β γ f n V.1 V'.1) (t / 2)
      | false => P.get (map2Q α β γ f n V.2 V'.2) (t / 2)) = _
    rw [ih, ih]
    show _ = f (match Nat.beq (t % 2) 0 with
      | true => P.get V.1 (t / 2)
      | false => P.get V.2 (t / 2)) (match Nat.beq (t % 2) 0 with
      | true => P.get V'.1 (t / 2)
      | false => P.get V'.2 (t / 2))
    cases Nat.beq (t % 2) 0 <;> rfl

@[reducible] def andQ (n : Nat) : P Bool n → Bool :=
  @Nat.rec (fun n => P Bool n → Bool) (fun a => a) (fun _ ih p => anQ (ih p.1) (ih p.2)) n

theorem andQ_get {n : Nat} (V : P Bool n) (h : andQ n V = true) (t : Nat) : V.get t = true := by
  induction n generalizing t with
  | zero => exact h
  | succ n ih =>
    have h : anQ (andQ n V.1) (andQ n V.2) = true := h
    rw [anQ_eq, Bool.and_eq_true] at h
    show (match Nat.beq (t % 2) 0 with
      | true => P.get V.1 (t / 2)
      | false => P.get V.2 (t / 2)) = true
    split
    · exact ih _ h.1 _
    · exact ih _ h.2 _

/-! ## Machines from tables -/

def mkB {n0 n1 n2 n3 n4 n5 n6 n7 : Nat} (r0 : P BR n0) (r1 : P BR n1) (r2 : P BR n2) (r3 : P BR n3) (r4 : P BR n4)
    (r5 : P BR n5) (r6 : P BR n6) (r7 : P BR n7) : Mch := fun d t τ =>
  (match d with
    | 0 => r0.get t | 1 => r1.get t | 2 => r2.get t | 3 => r3.get t | 4 => r4.get t | 5 => r5.get t | 6 => r6.get t | _ => r7.get t).2.getD τ []

def mkU {n2 n3 n4 n5 n6 n7 : Nat} (r2 : P Row n2) (r3 : P Row n3) (r4 : P Row n4)
    (r5 : P Row n5) (r6 : P Row n6) (r7 : P Row n7) : Mch := fun d t =>
  selR (match d with
    | 0 => r2.get t | 1 => r2.get t | 2 => r2.get t | 3 => r3.get t | 4 => r4.get t | 5 => r5.get t | 6 => r6.get t | _ => r7.get t)

/-- `selR` with direct recursors. -/
@[reducible] def selQ (R : Row) (τ : Nat) : List (Nat × Nat) :=
  @Bool.rec (fun _ => List (Nat × Nat))
    (@Bool.rec (fun _ => List (Nat × Nat))
      (@Bool.rec (fun _ => List (Nat × Nat)) (ntQ _ (ntQ _ R.X 1) 0) (ntQ _ (ntQ _ R.X 0) 1) (Nat.beq τ 8))
      (ntQ _ (ntQ _ R.X 0) 0) (Nat.beq τ 7))
    (ntQ _ R.N τ) (Nat.ble τ 6)

theorem selQ_eq (R : Row) (τ : Nat) : selQ R τ = selR R τ := by
  unfold selQ selR
  simp only [ntQ_eq]
  by_cases h : τ < 7
  · rw [ite_eq_left h, Nat.ble_eq_true_of_le (by omega : τ ≤ 6)]
  · rw [ite_eq_right h, show Nat.ble τ 6 = false from Bool.eq_false_iff.2 fun e => h (by have := Nat.le_of_ble_eq_true e; omega)]
    by_cases h7 : τ = 7
    · subst h7; rfl
    · rw [ite_eq_right h7, show Nat.beq τ 7 = false from Bool.eq_false_iff.2 fun e => h7 (Nat.eq_of_beq_eq_true e)]
      by_cases h8 : τ = 8
      · subst h8; rfl
      · rw [ite_eq_right h8, show Nat.beq τ 8 = false from Bool.eq_false_iff.2 fun e => h8 (Nat.eq_of_beq_eq_true e)]

/-- Sum of the coefficients at most `c`, targets below `m`. -/
@[reducible] def szQ (c m : Nat) (l : List (Nat × Nat)) (a : Nat) : Bool :=
  @List.rec (Nat × Nat) (fun _ => Nat → Bool) (fun a => Nat.ble a c)
    (fun y _ ih a => anQ (Nat.ble (Nat.succ y.2) m) (ih (Nat.add a y.1))) l a

theorem szQ_ok {c m : Nat} {l : List (Nat × Nat)} {a : Nat} (h : szQ c m l a = true) :
    a + S l (fun y => y.1) ≤ c ∧ ∀ y ∈ l, y.2 < m := by
  induction l generalizing a with
  | nil => exact ⟨Nat.le_of_ble_eq_true h, fun y hy => by cases hy⟩
  | cons y l ih =>
    have h : anQ (Nat.ble (Nat.succ y.2) m) (szQ c m l (Nat.add a y.1)) = true := h
    rw [anQ_eq, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := ih h.2
    refine ⟨?_, fun z hz => ?_⟩
    · rw [S_cons]
      have : Nat.add a y.1 = a + y.1 := rfl
      omega
    · cases hz with
      | head => exact Nat.le_of_ble_eq_true h.1
      | tail _ hz => exact h2 z hz

/-- Sizes of a row, for the ten types. -/
@[reducible] def szQ10 (s m : Nat) (f : Nat → List (Nat × Nat)) : Bool :=
  alQ 10 fun τ => szQ (Nat.pow 2 (Nat.add (ntN τ) s)) m (f τ) 0
where @[reducible] ntN (τ : Nat) : Nat := @Bool.rec (fun _ => Nat) (@Bool.rec (fun _ => Nat) 2 1 (Nat.beq τ 7)) τ (Nat.ble τ 6)

theorem ntN_eq (τ : Nat) : szQ10.ntN τ = lenT τ := by
  unfold szQ10.ntN lenT
  by_cases h : τ < 7
  · rw [ite_eq_left h, Nat.ble_eq_true_of_le (by omega : τ ≤ 6)]
  · rw [ite_eq_right h, show Nat.ble τ 6 = false from Bool.eq_false_iff.2 fun e => h (by have := Nat.le_of_ble_eq_true e; omega)]
    by_cases h7 : τ = 7
    · subst h7; rfl
    · rw [ite_eq_right h7, show Nat.beq τ 7 = false from Bool.eq_false_iff.2 fun e => h7 (Nat.eq_of_beq_eq_true e)]

theorem alQ_use {n : Nat} {p : Nat → Bool} (h : alQ n p = true) {t : Nat} (ht : t < n) : p t = true :=
  List.all_eq_true.1 (alQ_eq n p h) t (List.mem_range.2 ht)

theorem MOK.of {B : Mch} {s d m m' : Nat} {f : Nat → Nat → List (Nat × Nat)} (hf : ∀ t τ, B d t τ = f t τ)
    (h : ∀ t < m, szQ10 s m' (f t) = true) : MOK B s d m m' := by
  intro t ht τ hτ
  have := szQ_ok (alQ_use (h t ht) hτ)
  rw [ntN_eq, Nat.zero_add] at this
  rw [hf]
  exact this

theorem MAll.of {B : Mch} {s : Nat} {N : Nat → Nat} (h0 : MOK B s 7 (N 1) (N 0)) (h1 : MOK B s 6 (N 2) (N 1))
    (h2 : MOK B s 5 (N 3) (N 2)) (h3 : MOK B s 4 (N 4) (N 3)) (h4 : MOK B s 3 (N 5) (N 4)) (h5 : MOK B s 2 (N 6) (N 5)) :
    MAll B s N 6 := by
  intro k hk
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

/-! ## The values at the end -/

/-- Digits of a packed literal. -/
def dgT (w : Nat) {n : Nat} (V : P Nat n) (t i : Nat) : Nat := if i < 31 then dig w (V.get t) i else 0

theorem dgT_zero (w : Nat) {n : Nat} (V : P Nat n) (t i : Nat) (h : 31 ≤ i) : dgT w V t i = 0 := ite_eq_right (by omega)

/-- `x` has at most 31 digits, all at most `M`. -/
def topB (w M x : Nat) : Bool := Nat.blt x (2 ^ (w * 31)) && (List.range 31).all fun i => Nat.ble (dig w x i) M

theorem Pk.top {w M m n s : Nat} {V : P Nat n} {B : Mch} (h : ∀ t < m, topB w M (V.get t) = true) :
    Pk w m V (LL s B (dgT w V) 0) [] [[]] ∧ ∀ t < m, ∀ i, dgT w V t i ≤ M := by
  constructor
  · refine Pk.base (fun t ht i => ?_) fun t _ n hn => dgT_zero w V t n hn
    have h1 := h t ht
    simp only [topB, Bool.and_eq_true] at h1
    unfold dgT
    split
    · rfl
    · have : V.get t < (2 ^ w) ^ 31 := by rw [← Nat.pow_mul]; exact Nat.le_of_ble_eq_true h1.1
      exact dig_big this (by omega)
  · intro t ht i
    have h1 := h t ht
    simp only [topB, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h1
    unfold dgT
    split
    · exact Nat.le_of_ble_eq_true (h1.2 i (by assumption))
    · exact Nat.zero_le _

/-- Units of the values for `n` officers, from a list of exponents. -/
def sgL (l : List Nat) (n : Nat) : Nat := 2 ^ l.getD n 0

/-- The exact values at the end are bounded by the small numbers. -/
theorem ULe.base {T : Tab} {n : Nat} {rr V U : P Nat n} {sg : Nat → Nat} {w : Nat} (UB : Mch) (hV : VecOK T rr V (Hv hX) 1)
    (h : ∀ t < 2 ^ n, ((List.range 31).all fun i => Nat.ble (dig W (V.get t) (8 * i)) (sg i * dig w (U.get t) i)) = true) :
    ULe (Hv hX) UB (fun t i => sg (i / 8) * dgT w U t (i / 8)) 0 T := by
  obtain ⟨G, h1, h2⟩ := hV
  intro π t ht κ i
  show Hv hX π i ≤ sg (i / 8) * dgT w U t (i / 8)
  rw [Hv_row]
  unfold dgT
  by_cases hi : i / 8 < 31
  · rw [ite_eq_left hi]
    have h3 := h2 π t ht (8 * (i / 8))
    have h4 := (h1 π t ht).dg (8 * (i / 8))
    rw [Nat.one_mul, ← h4] at h3
    refine Nat.le_trans h3 ?_
    have h5 := List.all_eq_true.1 (h (t % 2 ^ n) (Nat.mod_lt _ (Nat.two_pow_pos n))) (i / 8) (List.mem_range.2 hi)
    rw [get_mod, get_mod] at h5
    exact Nat.le_of_ble_eq_true h5
  · have : Hv hX π (8 * (i / 8)) = 0 := by unfold Hv; exact ite_eq_right (by omega)
    rw [this]; exact Nat.zero_le _

/-- Packed values for the evaluation. -/
def packV (sg : Nat → Nat) (w x : Nat) : Nat :=
  S (List.range 39) fun n => Nat.mul (Nat.mul (if n < 31 then sg n * dig w x n else 0) (rep 8)) (2 ^ (Nat.mul Rw n))

def packB (sg : Nat → Nat) (w x r y : Nat) : Bool :=
  Nat.beq y (packV sg w x) && Nat.ble r 39 && (List.range 31).all fun n =>
    Nat.ble (sg n * dig w x n) (if n < r then 2 ^ Pb else 0)

theorem VecF.top {m n : Nat} {rr V C : P Nat n} {sg : Nat → Nat} {w : Nat}
    (h : ∀ t < m, packB sg w (C.get t) (rr.get t) (V.get t) = true) :
    VecF m rr V (fun t i => sg (i / 8) * dgT w C t (i / 8)) 1 := by
  have hPW : (2 : Nat) ^ Pb < 2 ^ W := Nat.pow_lt_pow_right (by decide) (by unfold Pb W; decide)
  have key : ∀ t < m, V.get t = packV sg w (C.get t) ∧ rr.get t ≤ 39 ∧
      ∀ i, sg (i / 8) * dgT w C t (i / 8) ≤ if i / 8 < rr.get t then 2 ^ Pb else 0 := by
    intro t ht
    have h1 := h t ht
    simp only [packB, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h1
    refine ⟨Nat.eq_of_beq_eq_true h1.1.1, Nat.le_of_ble_eq_true h1.1.2, fun i => ?_⟩
    unfold dgT
    by_cases hi : i / 8 < 31
    · rw [ite_eq_left hi]; exact Nat.le_of_ble_eq_true (h1.2 _ hi)
    · rw [ite_eq_right hi, Nat.mul_zero]; exact Nat.zero_le _
  refine ⟨fun t i => sg (i / 8) * dgT w C t (i / 8), fun t ht => ?_, fun t _ i => Nat.le_of_eq (Nat.one_mul _).symm⟩
  obtain ⟨h1, h2, h3⟩ := key t ht
  have e : packV sg w (C.get t) = S (List.range 312) fun i => sg (i / 8) * dgT w C t (i / 8) * (2 ^ W) ^ i := by
    rw [show 312 = 8 * 39 from rfl, S_blocks]
    unfold packV
    apply S_congr; intro n _
    have e0 : (if n < 31 then sg n * dig w (C.get t) n else 0) = sg n * dgT w C t n := by unfold dgT; split <;> simp
    rw [e0]
    show sg n * dgT w C t n * rep 8 * 2 ^ (Rw * n) = _
    unfold rep
    rw [← S_mul_left, ← S_mul_right]
    apply S_congr; intro j hj
    have hj := List.mem_range.1 hj
    rw [show (8 * n + j) / 8 = n by omega, Rw_eq, Nat.pow_add, ← Nat.pow_mul,
      ← Nat.pow_mul, ← Nat.mul_assoc W 8 n, Nat.one_mul]
    ac_rfl
  refine ⟨?_, fun i => ?_, fun i hi => ?_, h2⟩
  · rw [h1, e]
    refine Dg.of_sum _ (fun i => Nat.lt_of_le_of_lt (h3 i) ?_) (fun i hi => ?_)
    · split
      · exact hPW
      · exact Nat.two_pow_pos _
    · have := h3 i
      rw [ite_eq_right (by omega)] at this
      omega
  · refine Nat.le_trans (h3 i) ?_
    split
    · exact Nat.le_refl _
    · exact Nat.zero_le _
  · have := h3 i
    rw [ite_eq_right (by omega)] at this
    exact Nat.le_zero.1 this

/-! ## Lists of types of the last two files -/

/-- Types of the files 6 and 7, sorted by the number of pawns: class 0 without special types, class 1 with a special type on
file 6, class 2 on file 7. -/
def KS (cl : Nat) : List (List Nat) :=
  let A := List.range 7; let X := [7, 8, 9]
  let l := match cl with
    | 0 => A.flatMap fun a => A.map fun b => [a, b]
    | 1 => X.flatMap fun a => A.map fun b => [a, b]
    | _ => A.flatMap fun a => X.map fun b => [a, b]
  (List.range 13).flatMap fun s => l.filter fun κ => Nat.beq (ln κ) s

/-- Those with at most `c` pawns. -/
def Kc (cl c : Nat) : List (List Nat) := (KS cl).filter fun κ => Nat.ble (ln κ) c

/-- What the steps need to know about a list `K`. -/
structure KF (q : Nat) (K : List (List Nat)) (cK N : Nat) : Prop where
  b : KB q cK K = true
  l : K.length = N
  h : Nat.ble N 49 = true

theorem Kc_pre : ∀ cl < 3, ∀ c < 17, ∀ c' ≤ c, Kc cl c' <+: Kc cl c := by
  have : ((List.range 3).all fun cl => (List.range 17).all fun c => (List.range (c + 1)).all fun c' =>
      (Kc cl c').isPrefixOf (Kc cl c)) = true := by decide +kernel
  intro cl h1 c h2 c' h3
  exact List.isPrefixOf_iff_prefix.1 (List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 this cl
    (List.mem_range.2 h1)) c (List.mem_range.2 h2)) c' (List.mem_range.2 (by omega)))

/-- Types of the files 2 to 5 that can occur together with class `cl`. -/
def admB (cl a b c d : Nat) : Bool :=
  (List.range 8).any fun F => spB F 2 a && spB F 3 b && spB F 4 c && spB F 5 d &&
    (match cl with | 0 => true | 1 => spB F 6 7 | _ => spB F 7 7)

theorem cover {F : Nat} (hF : F < 8) {κ : List Nat} (h : SpL F 6 κ) :
    ∃ cl < 3, ∃ a b c d, a < 10 ∧ b < 10 ∧ c < 10 ∧ d < 10 ∧ admB cl a b c d = true ∧
      ∃ κ' ∈ Kc cl (ln κ'), κ = [a, b, c, d] ++ κ' := by
  match κ, h with
  | [a, b, c, d, e, f], ⟨h2, h3, h4, h5, h6, h7, _⟩ =>
    have key : ((List.range 8).all fun F => (List.range 10).all fun e => (List.range 10).all fun f =>
        !(spB F 6 e && spB F 7 f) || ((List.range 3).any fun cl => decide ([e, f] ∈ Kc cl (ln [e, f])) &&
          (match cl with | 0 => true | 1 => spB F 6 7 | _ => spB F 7 7))) = true := by decide +kernel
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
    (h : ∀ cl < 3, ∀ d < 10, ∀ c < 10, ∀ b < 10, ∀ a < 10, admB cl a b c d = true → ln [a, b, c, d] ≤ 16 →
      Blk UB B u v A s sa 6 m [a, b, c, d] (Kc cl (16 - ln [a, b, c, d]))) :
    ∀ F < 8, ∀ κ, SpL F 6 κ → ln κ ≤ 16 → ∃ pre K, Blk UB B u v A s sa 6 m pre K ∧ ∃ κ' ∈ K, κ = pre ++ κ' := by
  intro F hF κ hκ hl
  obtain ⟨cl, h1, a, b, c, d, ha, hb, hc, hd, h2, κ', h3, rfl⟩ := cover hF hκ
  rw [ln_append] at hl
  refine ⟨_, _, h cl h1 d hd c hc b hb a ha h2 (by omega), κ', ?_, rfl⟩
  unfold Kc at h3 ⊢
  rw [List.mem_filter] at h3 ⊢
  exact ⟨h3.1, Nat.ble_eq_true_of_le (by omega)⟩

theorem lt3 {p : Nat → Prop} (h0 : p 0) (h1 : p 1) (h2 : p 2) : ∀ t < 3, p t := by
  intro t ht
  rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2) with rfl | rfl | rfl <;> assumption

theorem lt10 {p : Nat → Prop} (h0 : p 0) (h1 : p 1) (h2 : p 2) (h3 : p 3) (h4 : p 4) (h5 : p 5) (h6 : p 6) (h7 : p 7)
    (h8 : p 8) (h9 : p 9) : ∀ t < 10, p t := by
  intro t ht
  rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

/-! ## Steps with written out tables -/

/-- `St` is one step of the exact machine. -/
def UStep (w M : Nat) (UB : Mch) (u : Nat → Nat → Nat) (k m m' : Nat) {n n' : Nat} (τ : Nat) (St : P Nat n' → P Nat n) : Prop :=
  ∀ (V : P Nat n') (pre : List Nat) (K : List (List Nat)) (q cK N : Nat), KF q K cK N → Pk w m' V (LL 0 UB u k) pre K →
    preB w M 0 q cK (k + 1) (τ :: pre) = true → Pk w m (St V) (LL 0 UB u (k + 1)) (τ :: pre) K

theorem UStep.of {w M k m m' n n' τ : Nat} (hw : Nat.ble 1 w = true) {UB : Mch} {N : Nat → Nat} (hB : MAll UB 0 N 6)
    {u : Nat → Nat → Nat} (hv : ∀ t < N 0, ∀ n, u t n ≤ M) (hk : Nat.blt k 6 = true) (hm : N (k + 1) = m) (hm' : N k = m')
    {St : P Nat n' → P Nat n} {rows : P Row n} {f : P Nat n' → Row → Nat} (hf : ∀ V R, f V R = sm V (selR R τ))
    (hR : ∀ t, UB (7 - k) t = selR (rows.get t)) (hS : ∀ V, St V = P.map (f V) rows) : UStep w M UB u k m m' τ St := by
  intro V pre K q cK _ hK h hp
  refine Pk.up (Nat.le_of_ble_eq_true hw) hB hv (Nat.le_of_ble_eq_true hk) hm hm' h hK.b hp fun t _ => ?_
  rw [hS, P.get_map, hf, hR]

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

theorem fU (n : Nat) (V : P Nat n) (τ : Nat) (R : Row) : smQ n V (selQ R τ) = sm V (selR R τ) := by rw [smQ_eq, selQ_eq]
theorem fL (n : Nat) (V : P Nat n) (τ s msk : Nat) (R : BR) : Nat.land (Nat.shiftRight (smQ n V (ntQ _ R.2 τ)) s) msk =
    Nat.land (Nat.shiftRight (sm V (R.2.getD τ [])) s) msk := by rw [smQ_eq, ntQ_eq]

/-- Restriction to a shorter list. -/
theorem Pk.cutQ {w m n : Nat} {V : P Nat n} {f : Nat → List Nat → Nat → Nat} {pre : List Nat} {cl c c' cK N mk : Nat}
    (h : Pk w m V f pre (Kc cl c)) (hF : KF 2 (Kc cl c') cK N) (hmk : mk = 2 ^ (w * (31 * N)) - 1)
    (hc : (Nat.blt cl 3 && Nat.blt c 17 && Nat.ble c' c) = true) :
    Pk w m (mapQ Nat Nat (fun x => Nat.land x mk) n V) f pre (Kc cl c') := by
  simp only [Bool.and_eq_true] at hc
  refine h.cut (Kc_pre cl (Nat.le_of_ble_eq_true hc.1.1) c (Nat.le_of_ble_eq_true hc.1.2) c' (Nat.le_of_ble_eq_true hc.2))
    fun t _ => ?_
  rw [mapQ_get, hF.l, hmk]

/-- Two lists behind each other. -/
theorem Pk.catQ {w m n N : Nat} (hw : Nat.ble 1 w = true) {V1 V2 : P Nat n} {f : Nat → List Nat → Nat → Nat} {K1 K2 K : List (List Nat)}
    (h1 : Pk w m V1 f [] K1) (h2 : Pk w m V2 f [] K2) (hN : Nat.beq (w * (31 * K1.length)) N = true) (hK : K1 ++ K2 = K) :
    Pk w m (map2Q Nat Nat Nat (fun x y => Nat.add x (Nat.shiftLeft y N)) n V1 V2) f [] K := by
  rw [← hK]
  refine Pk.cat (Nat.le_of_ble_eq_true hw) h1 h2 fun t _ => ?_
  rw [map2Q_get, Nat.eq_of_beq_eq_true hN]

/-! ## The comparison -/

/-- One state. -/
@[reducible] def cmQ (sa n : Nat) (VC : P Nat n) (Hg : Nat) (l : List (Nat × Nat)) (x : Nat) : Bool :=
  Nat.beq (Nat.land (Nat.sub (Nat.add (smQ n VC l) Hg) (Nat.mul (2 ^ sa) x)) Hg) Hg

/-- `Ck` is the comparison of all states. -/
def CmpOK (sa : Nat) {n n' : Nat} (At : P (List (Nat × Nat)) n) (Ck : P Nat n' → Nat → P Nat n → P Bool n) : Prop :=
  ∀ VC Hg VU, Ck VC Hg VU = map2Q _ _ _ (cmQ sa n' VC Hg) n At VU

theorem Blk.ofQ {w m p n n' cK M s sa ua N : Nat} {UB B : Mch} {u v : Nat → Nat → Nat} {At : P (List (Nat × Nat)) n}
    {Nu Nv : Nat → Nat} (hw : Nat.ble 1 w = true) (hU : MAll UB 0 Nu 6) (hu : ∀ t < Nu 0, ∀ n, u t n ≤ M)
    (hC : MAll B s Nv 6) (hv : ∀ t < Nv 0, ∀ n, v t n ≤ M) (hm : Nu 6 = m) (hp : Nv 6 = p)
    (hA : AOK (fun t => At.get t) sa m p) (hua : Nat.ble ua sa = true) {Ck : P Nat n' → Nat → P Nat n → P Bool n} (hCk : CmpOK ua At Ck)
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

theorem hg_ok {w L x : Nat} (hw : Nat.ble 1 w = true)
    (h : Nat.beq x (S (List.range L) fun j => (if j < L then 2 ^ (w - 1) else 0) * (2 ^ w) ^ j) = true) :
    Dg w x fun i => if i < L then 2 ^ (w - 1) else 0 := by
  rw [Nat.eq_of_beq_eq_true h]
  have := Nat.le_of_ble_eq_true hw
  refine Dg.of_sum _ (fun i => ?_) fun i hi => ite_eq_right (by omega)
  split
  · exact Nat.pow_lt_pow_right (by decide) (by omega)
  · exact Nat.two_pow_pos _

theorem msk_ok {w L c x : Nat} (hc : Nat.blt c (2 ^ w) = true)
    (h : Nat.beq x (S (List.range L) fun j => (if j < L then c else 0) * (2 ^ w) ^ j) = true) :
    Dg w x fun i => if i < L then c else 0 := by
  rw [Nat.eq_of_beq_eq_true h]
  refine Dg.of_sum _ (fun i => ?_) fun i hi => ite_eq_right (by omega)
  split
  · exact Nat.le_of_ble_eq_true hc
  · exact Nat.two_pow_pos _

theorem an1 {a b : Bool} (h : anQ a b = true) : a = true := by rw [anQ_eq, Bool.and_eq_true] at h; exact h.1
theorem an2 {a b : Bool} (h : anQ a b = true) : b = true := by rw [anQ_eq, Bool.and_eq_true] at h; exact h.2

theorem MOK.ofU {B : Mch} {d m m' n : Nat} {rows : P Row n} (hf : ∀ t, B d t = selR (rows.get t))
    (h : ∀ t < m, szQ10 0 m' (selQ (gtQ Row n rows t)) = true) : MOK B 0 d m m' :=
  MOK.of (f := fun t => selQ (rows.get t)) (fun t τ => by rw [hf, selQ_eq]) fun t ht => by
    have := h t ht; rwa [gtQ_eq] at this

theorem MOK.ofL {B : Mch} {s d m m' n : Nat} {rows : P BR n} (hf : ∀ t τ, B d t τ = (rows.get t).2.getD τ [])
    (h : ∀ t < m, szQ10 s m' (ntQ _ (gtQ BR n rows t).2) = true) : MOK B s d m m' :=
  MOK.of (f := fun t => ntQ _ (rows.get t).2) (fun t τ => by rw [hf, ntQ_eq]) fun t ht => by
    have := h t ht; rwa [gtQ_eq] at this

theorem AOK.of {n sa m p : Nat} {At : P (List (Nat × Nat)) n}
    (h : ∀ t < m, szQ (Nat.pow 2 sa) p (gtQ _ n At t) 0 = true) : AOK (fun t => At.get t) sa m p := by
  intro t ht
  have h1 := h t ht
  rw [gtQ_eq] at h1
  have h2 := szQ_ok h1
  rw [Nat.zero_add] at h2
  exact h2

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

/-- The state numbers of a table are below `m`. -/
theorem TabOK.lt {n n' d m : Nat} {T T' : Tab} {rows : P Row n} {rr : P Nat n} {rr' : P Nat n'}
    (h : TabOK d m T T' rows rr rr') (π : PS) (t : Nat) (ht : Ix T π t) : t < m := (h.row ht).1

/-- Sizes for all steps that are used more than once. -/
theorem Rel.step' {B : Mch} {top : Nat → Nat → Nat} {k k' d m n n' p g f E E' : Nat} {T T' : Tab} {rows : P Row n}
    {rr : P Nat n} {rr' : P Nat n'} {A : Nat → List (Nat × Nat)} (h : Rel (Hv hX) B top k T' A E E')
    (hd : Nat.beq d (7 - k) = true) (hk : Nat.beq k' (k + 1) = true) (hT : TabOK d m T T' rows rr rr')
    (hB : ∀ t < m, ((List.range 10).all fun τ => cmpL p g f (flatA A (selR (rows.get t) τ)) (B d t τ)) = true) :
    Rel (Hv hX) B top k' T (fun t => [(1, t)]) (g * E) (E' * f) := by
  cases Nat.eq_of_beq_eq_true hd
  cases Nat.eq_of_beq_eq_true hk
  exact h.step (Hv_dead hX) hT fun t ht τ hτ => List.all_eq_true.1 (hB t ht) τ (List.mem_range.2 hτ)

/-! ## The entry of the evaluation, with reducible definitions only

The kernel then unfolds this side first when it compares it with the written out tables. -/

abbrev hdQ (l : List Nat) : Nat := @List.rec Nat (fun _ => Nat) 0 (fun a _ _ => a) l
abbrev tlQ (l : List Nat) : List Nat := @List.rec Nat (fun _ => List Nat) [] (fun _ l _ => l) l

abbrev appQ (a : Nat) : Cur a → List Nat → Nat :=
  @Nat.rec (fun a => Cur a → List Nat → Nat) (fun v _ => v) (fun _ ih f l => ih (f (hdQ l)) (tlQ l)) a

theorem appQ_eq (a : Nat) (F : Cur a) (l : List Nat) : appQ a F l = app a F l := by
  induction a generalizing l with
  | zero => rfl
  | succ a ih =>
    show appQ a (F (hdQ l)) (tlQ l) = app a (F (l.headD 0)) l.tail
    rw [ih]; cases l <;> rfl

abbrev mpQ (f : Nat → Nat) (tl : List Nat) (n : Nat) : Nat → List Nat :=
  @Nat.rec (fun _ => Nat → List Nat) (fun _ => tl) (fun _ ih a => f a :: ih (Nat.succ a)) n

theorem mpQ_eq (f : Nat → Nat) (tl : List Nat) (n a : Nat) : mpQ f tl n a = (List.range n).map (fun i => f (a + i)) ++ tl := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    show f a :: mpQ f tl n (a + 1) = _
    rw [ih, List.range_succ_eq_map, List.map_cons, List.map_map, List.cons_append]
    congr 2
    apply List.map_congr_left; intro i _
    show f (a + 1 + i) = f (a + (i + 1))
    congr 1; omega

abbrev mp2Q (f : Nat → Nat → Nat) (u n : Nat) : Nat → List Nat :=
  @Nat.rec (fun _ => Nat → List Nat) (fun _ => []) (fun _ ih j => mpQ (f j) (ih (Nat.succ j)) u 0) n

theorem mp2Q_eq (f : Nat → Nat → Nat) (u n j : Nat) :
    mp2Q f u n j = (List.range n).flatMap fun i => (List.range u).map fun t => f (j + i) t := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    show mpQ (f j) (mp2Q f u n (j + 1)) u 0 = _
    rw [mpQ_eq, ih, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    congr 1
    · apply List.map_congr_left; intro i _; rw [Nat.zero_add, Nat.add_zero]
    · congr 1; funext i; apply List.map_congr_left; intro t _
      show f (j + 1 + i) t = f (j + (i + 1)) t
      congr 1; omega

abbrev argR (sb n : Nat) (V : P Nat n) (R : BR) (τ : Nat) : Nat := rnd sb (repT R.1) (smQ n V (ntQ _ R.2 τ))

abbrev leafR (sb a : Nat) (F : Cur a) (s : Nat) (sp : Bool) (J u n : Nat) (V : P Nat n) (R : BR) : Nat :=
  rnd s (repT R.1) (appQ a F (mpQ (argR sb n V R) (@Bool.rec (fun _ => List Nat) []
    (mp2Q (fun j t => argR sb n V R (xt j t)) (Nat.succ u) (Nat.succ J) 0) sp) 7 0))

theorem leafR_eq (sb a : Nat) (F : Cur a) (s : Nat) (sp : Bool) (J u n : Nat) (V : P Nat n) (R : BR) :
    leafR sb a F s sp J u n V R = leaf6 sb a F s sp J u V R := by
  have h : ∀ τ, argR sb n V R τ = arg6 sb V R τ := fun τ => by unfold argR arg6; rw [ntQ_eq, smQ_eq]
  unfold leafR leaf6 args6
  rw [appQ_eq, mpQ_eq, mp2Q_eq]
  simp only [h, Nat.zero_add]
  cases sp <;> rfl

end

end Chess.R6
