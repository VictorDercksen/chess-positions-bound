import Lean
import ChessBound.R6TabKer
import ChessBound.R6Const
import ChessBound.R6Iface
/-!
# Table for typed squares, part 3: comparison of a row with limits that differ from digit to digit

`chkR` is the check for one class vector `v` at `D`'s king; `chkR_ok` says what it gives.
-/

namespace Chess.R5.T.Typ
open Count
set_option linter.constructorNameAsVariable false
set_option exponentiation.threshold 1000000
set_option maxRecDepth 100000

/-! ## Limits of the types of squares, masks -/

/-- The vector `v` is possible at a king of type `t`. -/
def lmt (t v : Nat) : Bool :=
  Nat.ble (v / 45) (R6.lim6 t .o) && (Nat.ble (v / 9 % 5) (R6.lim6 t .g) && Nat.ble (v % 9) (R6.lim6 t .h))

noncomputable def cn (b : Bool) : Nat := Bool.rec 0 1 b

/-- Which of the three limits is valid for the vector `j` at `M`'s king. -/
def ind (g j : Nat) : Bool := match g with
  | 0 => lmt 0 j
  | 1 => !lmt 0 j && lmt 2 j
  | _ => !lmt 0 j && !lmt 2 j

/-- Numbers with one digit for every vector. -/
noncomputable def ones (φ : Nat → Nat) : Nat := Sr (List.range 225) fun j => Nat.mul (φ j) (Nat.pow B j)

open Lean Elab Command in
/-- Writes the masks as literals (checked below). -/
elab "mkMasks" : command => do
  let put := fun (s : String) (x : Nat) => liftCoreM do addDecl (.defnDecl { name := .str `Chess.R5.T.Typ s, levelParams := [], type := mkConst ``Nat, value := mkRawNatLit x, hints := .abbrev, safety := .safe })
  let sm := fun (φ : Nat → Nat) => (List.range 225).foldl (fun x j => x + (φ j) <<< (144 * j)) 0
  for g in [0, 1, 2] do put s!"mk{g}" (sm fun j => if ind g j then 1 else 0)
  put "tops" (sm fun _ => 2 ^ 143)
  put "subs" (sm fun _ => 2 ^ 143 - 1)

mkMasks

theorem mk0_eq : mk0 = ones fun j => cn (ind 0 j) := by decide +kernel
theorem mk1_eq : mk1 = ones fun j => cn (ind 1 j) := by decide +kernel
theorem mk2_eq : mk2 = ones fun j => cn (ind 2 j) := by decide +kernel
theorem tops_eq : tops = ones fun _ => 2 ^ 143 := by decide +kernel
theorem subs_eq : subs = ones fun _ => 2 ^ 143 - 1 := by decide +kernel

theorem ones_eq (φ : Nat → Nat) : ones φ = S (List.range 225) fun j => φ j * B ^ j := by unfold ones; rw [Sr_eq]; rfl

/-! ## Comparison -/

noncomputable def cmpV (x L : Nat) : Bool := Nat.beq (Nat.land (Nat.add x (Nat.sub subs L)) tops) 0

theorem cmpV_ok (d l : Nat → Nat) (hd : ∀ j, d j < 2 ^ 143) (hl : ∀ j, l j < 2 ^ 143)
    (h : cmpV (S (List.range 225) fun j => d j * B ^ j) (S (List.range 225) fun j => l j * B ^ j) = true) (j : Nat) (hj : j < 225) :
    d j ≤ l j := by
  unfold cmpV at h
  have h := Nat.eq_of_beq_eq_true h
  have e0 : Nat.sub subs (S (List.range 225) fun j => l j * B ^ j) = S (List.range 225) fun j => (2 ^ 143 - 1 - l j) * B ^ j := by
    show subs - _ = _
    have : subs = (S (List.range 225) fun j => (2 ^ 143 - 1 - l j) * B ^ j) + S (List.range 225) fun j => l j * B ^ j := by
      rw [subs_eq, ones_eq, ← S_add]
      apply S_congr; intro i _
      rw [← Nat.add_mul]; congr 1
      have := hl i; omega
    rw [this, Nat.add_sub_cancel]
  have e1 : Nat.add (S (List.range 225) fun j => d j * B ^ j) (S (List.range 225) fun j => (2 ^ 143 - 1 - l j) * B ^ j) =
      S (List.range 225) fun j => (d j + (2 ^ 143 - 1 - l j)) * B ^ j := by
    rw [Nat.add_eq, ← S_add]; apply S_congr; intro i _; rw [Nat.add_mul]
  rw [e0, e1, tops_eq, ones_eq] at h
  have hland : ∀ x y : Nat, Nat.land x y = x &&& y := fun _ _ => rfl
  rw [hland] at h
  have h1 := congrArg (fun x => x / 2 ^ (144 * j) % 2 ^ 144) h
  simp only [Nat.and_div_two_pow, Nat.and_mod_two_pow, Nat.zero_div, Nat.zero_mod] at h1
  rw [Nat.pow_mul] at h1
  have hc : (2 : Nat) ^ 144 = B := rfl
  have hp : (2 : Nat) ^ 144 = 2 ^ 143 + 2 ^ 143 := by decide
  rw [hc, digits_range (fun j => d j + (2 ^ 143 - 1 - l j)) _ (fun i => by have := hd i; rw [← hc]; omega),
    digits_range (fun _ => 2 ^ 143) _ (fun _ => by rw [← hc]; omega), ite_eq_left hj, ite_eq_left hj] at h1
  have := top_bit (i := 143) (by have := hd j; omega) h1
  have := hl j
  omega

/-- The three factors as digits. -/
noncomputable def LVq (q0 q1 q2 : Nat) : Nat := Nat.add (Nat.mul q0 mk0) (Nat.add (Nat.mul q1 mk1) (Nat.mul q2 mk2))

def gq (q0 q1 q2 j : Nat) : Nat := if lmt 0 j = true then q0 else if lmt 2 j = true then q1 else q2

theorem LVq_eq (q0 q1 q2 : Nat) : LVq q0 q1 q2 = S (List.range 225) fun j => gq q0 q1 q2 j * B ^ j := by
  unfold LVq
  show q0 * mk0 + (q1 * mk1 + q2 * mk2) = _
  rw [mk0_eq, mk1_eq, mk2_eq, ones_eq, ones_eq, ones_eq, ← S_mul_left, ← S_mul_left, ← S_mul_left, ← S_add, ← S_add]
  apply S_congr; intro j _
  simp only [← Nat.mul_assoc, ← Nat.add_mul]
  congr 1
  unfold gq ind
  cases h0 : lmt 0 j <;> cases h2 : lmt 2 j <;> simp [cn]

/-- One row against one constant. -/
noncomputable def one (row c q0 q1 q2 : Nat) : Bool :=
  and (Nat.blt (Nat.mul c (Nat.add q0 (Nat.add q1 q2))) (2 ^ 143)) (cmpV row (Nat.mul c (LVq q0 q1 q2)))

theorem one_ok {d : Nat → Nat} (hd : ∀ j, d j < 2 ^ 143) {c q0 q1 q2 : Nat}
    (h : one (S (List.range 225) fun j => d j * B ^ j) c q0 q1 q2 = true) {j : Nat} (hj : j < 225) : d j ≤ c * gq q0 q1 q2 j := by
  unfold one at h
  have h : (Nat.blt (c * (q0 + (q1 + q2))) (2 ^ 143) && cmpV (S (List.range 225) fun j => d j * B ^ j) (c * LVq q0 q1 q2)) = true := h
  rw [Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨h1, h2⟩ := h
  have e : c * LVq q0 q1 q2 = S (List.range 225) fun j => (c * gq q0 q1 q2 j) * B ^ j := by
    rw [LVq_eq, ← S_mul_left]; apply S_congr; intro i _; rw [Nat.mul_assoc]
  rw [e] at h2
  refine cmpV_ok d _ hd (fun j => ?_) h2 j hj
  refine Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ ?_) h1
  unfold gq; split
  · omega
  · split <;> omega

/-! ## Rows of indices -/

noncomputable def rowE (U : List (List Nat)) (es : List Nat) : Nat → Nat :=
  List.rec (fun _ => 0) (fun E _ ih e => Nat.add (nth (nth U [] E) 0 e) (ih (Nat.succ e))) es

/-- Sum of `φ E e` along a row. -/
def along (φ : Nat → Nat → Nat) : List Nat → Nat → Nat
  | [], _ => 0
  | E :: es, e => φ E e + along φ es (e + 1)

/-- The row `es` from position `e` contains the conditions `min A (C - e)` for `k` positions. -/
def covL (A C : Nat) : List Nat → Nat → Nat → Bool
  | _, _, 0 => true
  | [], _, _ + 1 => false
  | E :: es, e, k + 1 => Nat.ble (min A (C - e)) E && covL A C es (e + 1) k

theorem covL_ok {φ : Nat → Nat → Nat} (hφ : ∀ E E' e, E ≤ E' → E' ≤ 8 → φ E e ≤ φ E' e) {A C : Nat} (es : List Nat)
    (h8 : ∀ E ∈ es, E ≤ 8) (e k : Nat) (h : covL A C es e k = true) :
    S (List.range k) (fun i => φ (min A (C - (e + i))) (e + i)) ≤ along φ es e := by
  induction es generalizing e k with
  | nil => cases k with
    | zero => exact Nat.le_refl _
    | succ k => cases h
  | cons E es ih => cases k with
    | zero => exact Nat.zero_le _
    | succ k =>
      simp only [covL, Bool.and_eq_true] at h
      rw [S_range_succ']
      have h1 := hφ _ _ e (Nat.le_of_ble_eq_true h.1) (h8 E List.mem_cons_self)
      have h2 := ih (fun x hx => h8 x (List.mem_cons_of_mem _ hx)) (e + 1) k h.2
      simp only [along, Nat.add_zero]
      have e3 : (fun i => φ (min A (C - (e + (i + 1)))) (e + (i + 1))) = fun i => φ (min A (C - (e + 1 + i))) (e + 1 + i) :=
        funext fun i => by rw [show e + (i + 1) = e + 1 + i by omega]
      rw [e3]
      omega

/-- The digits of a row. -/
theorem rowE_eq {P : List Nat} {X : List (List Nat)} {m : Nat} (hX : XOk X m) (hc : chkP0 P = true) {v : Nat} (hv : v < 225)
    (hm : m + sz v ≤ 30) (es : List Nat) (h8 : ∀ E ∈ es, E ≤ 8) (e : Nat) (he : e + es.length ≤ 9) :
    rowE (Udq P X (sz v) v) es e = S (List.range 225) fun j => along (fun E e => uval (cfP P) wf m v E e j) es e * B ^ j := by
  induction es generalizing e with
  | nil => symm; simp only [along, Nat.zero_mul, S_zero]; rfl
  | cons E es ih =>
    show nth (nth (Udq P X (sz v) v) [] E) 0 e + rowE (Udq P X (sz v) v) es (e + 1) = _
    simp only [List.length_cons] at he
    have hE := h8 E List.mem_cons_self
    rw [ih (fun x hx => h8 x (List.mem_cons_of_mem _ hx)) (e + 1) (by omega)]
    unfold Udq
    rw [nth_map _ _ (by omega), nth_map _ _ (by omega)]
    rw [blk_eq, Uq_eq hX hc hv (by omega), row_digit (cfP P) wf (cfP_lt hc) wf_lt hm _ (by omega), ← S_add]
    apply S_congr; intro j _
    simp only [along]; rw [Nat.add_mul]

theorem along_lt {φ : Nat → Nat → Nat} {K : Nat} (h : ∀ E e, φ E e ≤ K) (es : List Nat) (e : Nat) : along φ es e ≤ es.length * K := by
  induction es generalizing e with
  | nil => exact Nat.zero_le _
  | cons E es ih =>
    have := ih (e + 1); have := h E e
    simp only [along, List.length_cons, Nat.add_mul, Nat.one_mul]; omega

/-! ## The check of one vector -/

/-- Rows: at most 9 indices, each at most 8. -/
def okE (es : List Nat) : Bool := Nat.ble es.length 9 && es.all fun E => Nat.ble E 8

noncomputable def tst (U : List (List Nat)) (bE bI : Bool) (p0 p1 p2 q0 q1 q2 : Nat) (T : List (List Nat × Nat × Nat)) : Bool :=
  List.rec true (fun t _ ih => and (Bool.rec true (one (rowE U t.1 0) t.2.1 p0 p1 p2) bE)
    (and (Bool.rec true (one (rowE U t.1 0) t.2.2 q0 q1 q2) bI) ih)) T

theorem tst_ok {U : List (List Nat)} {bE bI : Bool} {p0 p1 p2 q0 q1 q2 : Nat} {T : List (List Nat × Nat × Nat)}
    (h : tst U bE bI p0 p1 p2 q0 q1 q2 T = true) : ∀ t ∈ T, (bE = true → one (rowE U t.1 0) t.2.1 p0 p1 p2 = true) ∧
      (bI = true → one (rowE U t.1 0) t.2.2 q0 q1 q2 = true) := by
  induction T with
  | nil => intro t ht; cases ht
  | cons s T ih =>
    have h : (Bool.rec true (one (rowE U s.1 0) s.2.1 p0 p1 p2) bE &&
      (Bool.rec true (one (rowE U s.1 0) s.2.2 q0 q1 q2) bI && tst U bE bI p0 p1 p2 q0 q1 q2 T)) = true := h
    rw [Bool.and_eq_true, Bool.and_eq_true] at h
    intro t ht
    rcases List.mem_cons.1 ht with rfl | ht
    · exact ⟨fun h1 => by subst h1; exact h.1, fun h1 => by subst h1; exact h.2.1⟩
    · exact ih h.2.2 t ht

/-- Smallest value over the types that allow the vector. -/
noncomputable def mnl (ok : Nat → Bool) (φ : Nat → Nat) (l : List Nat) : Nat :=
  List.rec (2 ^ 60) (fun t _ ih => Bool.rec ih (mn (φ t) ih) (ok t)) l

theorem mnl_le {ok : Nat → Bool} {φ : Nat → Nat} {l : List Nat} {t : Nat} (ht : t ∈ l) (h : ok t = true) : mnl ok φ l ≤ φ t := by
  induction l with
  | nil => cases ht
  | cons s l ih =>
    show (Bool.rec (mnl ok φ l) (mn (φ s) (mnl ok φ l)) (ok s) : Nat) ≤ _
    rcases List.mem_cons.1 ht with rfl | ht
    · rw [h]; show mn _ _ ≤ _; rw [mn_eq]; exact Nat.min_le_left _ _
    · cases ok s with
      | false => exact ih ht
      | true => show mn _ _ ≤ _; rw [mn_eq]; exact Nat.le_trans (Nat.min_le_right _ _) (ih ht)

/-- One certificate: letters `P` of `M`, number `μ` of marked men, factor `num / den`, weights `wo td`, `wh td` at `D`'s king in units
of `1 / D`, factors `fac` at group, type and number of officers (times `2 ^ 20`). -/
structure Ct where
  P : List Nat
  μ : Nat
  num : Nat
  den : Nat
  D : Nat
  wo : List Nat
  wh : List Nat
  fac : List (List (List Nat))

/-- Limit of a digit, divided by the constant. -/
noncomputable def Qv (c : Ct) (g v n td : Nat) : Nat :=
  c.num * nth (nth (nth c.fac [] g) [] td) 0 n * (nth c.wo 0 td ^ (v / 45 + v / 9 % 5) * nth c.wh 0 td ^ (v % 9)) * (3 ^ 8 * 7 ^ 8) /
    (c.den * 2 ^ 20 * c.D ^ (v / 45 + v / 9 % 5 + v % 9))

noncomputable def qmin (c : Ct) (tds : List Nat) (g v n : Nat) : Nat := mnl (fun t => lmt t v) (Qv c g v n) tds

noncomputable def chkR (c : Ct) (X : List (List Nat)) (p v n : Nat) (T : List (List Nat × Nat × Nat)) : Bool :=
  tst (Udq c.P X p v) (lmt 0 v || (lmt 1 v || lmt 2 v)) true
    (mn (qmin c [0, 1, 2] 0 v n) (mn (qmin c [0, 1, 2] 1 v n) (qmin c [0, 1, 2] 2 v n)))
    (mn (qmin c [0, 1, 2] 1 v n) (qmin c [0, 1, 2] 2 v n)) (qmin c [0, 1, 2] 2 v n)
    (mn (qmin c [3, 4, 5] 0 v n) (mn (qmin c [3, 4, 5] 1 v n) (qmin c [3, 4, 5] 2 v n)))
    (mn (qmin c [3, 4, 5] 1 v n) (qmin c [3, 4, 5] 2 v n)) (qmin c [3, 4, 5] 2 v n) T

theorem lmt_12 {j : Nat} (h : lmt 1 j = true) : lmt 2 j = true := by
  unfold lmt R6.lim6 at *
  simp only [Bool.and_eq_true] at *
  obtain ⟨h1, h2, h3⟩ := h
  have h1 : j / 45 ≤ 3 := Nat.le_of_ble_eq_true h1
  have h2 : j / 9 % 5 ≤ 2 := Nat.le_of_ble_eq_true h2
  have h3 : j % 9 ≤ 3 := Nat.le_of_ble_eq_true h3
  exact ⟨Nat.ble_eq_true_of_le h1, Nat.ble_eq_true_of_le h2, Nat.ble_eq_true_of_le (Nat.le_succ_of_le h3)⟩

/-- The digit limit is at most the factor of the group of `M`'s king. -/
theorem gq_le {tm j : Nat} (htm : tm < 6) (h : lmt tm j = true) (Q : Nat → Nat) :
    gq (mn (Q 0) (mn (Q 1) (Q 2))) (mn (Q 1) (Q 2)) (Q 2) j ≤ Q (R6.grp6 tm) := by
  unfold gq R6.grp6
  simp only [mn_eq]
  by_cases h0 : tm = 0
  · subst h0; simp only [h, ite_true]; omega
  · rw [ite_eq_right h0]
    by_cases h3 : tm < 3
    · have : lmt 2 j = true := by
        rcases (show tm = 1 ∨ tm = 2 by omega) with rfl | rfl
        · exact lmt_12 h
        · exact h
      simp only [h3, this, ite_true]; split <;> omega
    · simp only [h3, ite_false]; split
      · omega
      · split <;> omega

/-- What the check gives: a bound for every `tm`, `td` and `j`. -/
theorem chkR_ok {c : Ct} {X : List (List Nat)} {m v n : Nat} {T : List (List Nat × Nat × Nat)} (hX : XOk X m) (hc : chkP0 c.P = true)
    (hv : v < 225) (hm : m + sz v ≤ 30) (hT : T.all (fun t => okE t.1) = true) (h : chkR c X (sz v) v n T = true)
    {t : List Nat × Nat × Nat} (ht : t ∈ T) {tm td j : Nat} (htm : tm < 6) (htd : td < 6) (hj : j < 225) (h1 : lmt tm j = true)
    (h2 : lmt td v = true) :
    along (fun E e => uval (cfP c.P) wf m v E e j) t.1 0 ≤ (if td < 3 then t.2.1 else t.2.2) * Qv c (R6.grp6 tm) v n td := by
  have h8 := List.all_eq_true.1 hT t ht
  unfold okE at h8
  rw [Bool.and_eq_true, List.all_eq_true] at h8
  have hl := Nat.le_of_ble_eq_true h8.1
  have h8 : ∀ E ∈ t.1, E ≤ 8 := fun E hE => Nat.le_of_ble_eq_true (h8.2 E hE)
  have hb : ∀ j, along (fun E e => if j < 225 then uval (cfP c.P) wf m v E e j else 0) t.1 0 < 2 ^ 143 := fun j => by
    refine Nat.lt_of_le_of_lt (along_lt (K := 2 ^ 134) (fun E e => ?_) _ _) (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hl) (by decide))
    split
    · rename_i hj; exact uval_le _ wf (cfP_lt hc) wf_lt hm E e j hj
    · exact Nat.zero_le _
  have e1 : rowE (Udq c.P X (sz v) v) t.1 0 = S (List.range 225) fun j =>
      along (fun E e => if j < 225 then uval (cfP c.P) wf m v E e j else 0) t.1 0 * B ^ j := by
    rw [rowE_eq hX hc hv hm t.1 h8 0 (by omega)]
    apply S_congr; intro j hj
    rw [List.mem_range] at hj
    simp only [hj, ite_true]
  obtain ⟨hE, hI⟩ := tst_ok h t ht
  by_cases h3 : td < 3
  · rw [ite_eq_left h3]
    have hbE : (lmt 0 v || (lmt 1 v || lmt 2 v)) = true := by
      rcases (show td = 0 ∨ td = 1 ∨ td = 2 by omega) with rfl | rfl | rfl <;> simp [h2]
    have h4 := hE hbE
    rw [e1] at h4
    have h5 := one_ok hb h4 hj
    simp only [hj, ite_true] at h5
    refine Nat.le_trans h5 (Nat.mul_le_mul_left _ (Nat.le_trans (gq_le htm h1 fun g => qmin c [0, 1, 2] g v n) ?_))
    exact mnl_le (ok := fun t => lmt t v) (φ := Qv c (R6.grp6 tm) v n)
      (by rcases (show td = 0 ∨ td = 1 ∨ td = 2 by omega) with rfl | rfl | rfl <;> simp) h2
  · rw [ite_eq_right h3]
    have h4 := hI rfl
    rw [e1] at h4
    have h5 := one_ok hb h4 hj
    simp only [hj, ite_true] at h5
    refine Nat.le_trans h5 (Nat.mul_le_mul_left _ (Nat.le_trans (gq_le htm h1 fun g => qmin c [3, 4, 5] g v n) ?_))
    exact mnl_le (ok := fun t => lmt t v) (φ := Qv c (R6.grp6 tm) v n)
      (by rcases (show td = 3 ∨ td = 4 ∨ td = 5 by omega) with rfl | rfl | rfl <;> simp) h2

end Chess.R5.T.Typ
