import ChessBound.R6ExTbd
/-!
# Exact constants: an officer without a class instead of one with a class gives more letters for `M`
-/

namespace Chess.R5.T.Ex
open Count
set_option linter.constructorNameAsVariable false
set_option exponentiation.threshold 1000000
set_option maxRecDepth 100000

/-! ## Comparison of all digits -/

/-- All digits of `X` in base `2^40` are at most those of `Y`, all below `2^39`. -/
noncomputable def leD (SB TP X Y : Nat) : Bool :=
  and (and (Nat.beq (Nat.land X TP) 0) (Nat.beq (Nat.land Y TP) 0)) (Nat.beq (Nat.land (Nat.add X (Nat.sub SB Y)) TP) 0)

theorem land_dig (x y j : Nat) : (x &&& y) / (2 ^ 40) ^ j % 2 ^ 40 = (x / (2 ^ 40) ^ j % 2 ^ 40) &&& (y / (2 ^ 40) ^ j % 2 ^ 40) := by
  rw [← Nat.pow_mul, Nat.and_div_two_pow, Nat.and_mod_two_pow]

theorem bit39 {x : Nat} (h : x < 2 ^ 40) (h2 : x &&& 2 ^ 39 = 0) : x < 2 ^ 39 := by
  apply Nat.lt_of_not_le; intro h6
  have h4 : x.testBit 39 = false := by
    have := congrArg (fun z => Nat.testBit z 39) h2
    simp only [Nat.testBit_and, Nat.testBit_two_pow_self, Bool.and_true, Nat.zero_testBit] at this
    exact this
  have h7 := Nat.testBit_two_pow_add_eq (x - 2 ^ 39) 39
  rw [Nat.add_sub_cancel' h6, h4, Nat.testBit_lt_two_pow (by omega)] at h7
  cases h7

def dgN (N c : Nat) : Nat := S (List.range N) fun j => c * (2 ^ 40) ^ j

theorem small_dig {N X : Nat} (h : X &&& dgN N (2 ^ 39) = 0) {j : Nat} (hj : j < N) : X / (2 ^ 40) ^ j % 2 ^ 40 < 2 ^ 39 := by
  apply bit39 (Nat.mod_lt _ (by decide))
  have h1 := land_dig X (dgN N (2 ^ 39)) j
  unfold dgN at h1
  rw [digits_range (fun _ => 2 ^ 39) (2 ^ 40) (fun _ => by decide) N j, ite_eq_left hj] at h1
  rw [← h1]
  have h2 : X &&& S (List.range N) (fun j => 2 ^ 39 * (2 ^ 40) ^ j) = 0 := h
  rw [h2, Nat.zero_div, Nat.zero_mod]

theorem leD_ok {N SB TP X Y : Nat} (hS : SB = dgN N (2 ^ 39 - 1)) (hT : TP = dgN N (2 ^ 39)) (hX : X < (2 ^ 40) ^ N) (hY : Y < (2 ^ 40) ^ N)
    (h : leD SB TP X Y = true) {j : Nat} (hj : j < N) : X / (2 ^ 40) ^ j % 2 ^ 40 ≤ Y / (2 ^ 40) ^ j % 2 ^ 40 := by
  have h : ((Nat.beq (X &&& TP) 0 && Nat.beq (Y &&& TP) 0) && Nat.beq ((X + (SB - Y)) &&& TP) 0) = true := h
  rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff, beq_iff, beq_iff] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  rw [hT] at h1 h2 h3
  have bx := fun j hj => small_dig (j := j) h1 hj
  have bY := fun j hj => small_dig (j := j) h2 hj
  let x : Nat → Nat := fun j => X / (2 ^ 40) ^ j % 2 ^ 40
  let y : Nat → Nat := fun j => Y / (2 ^ 40) ^ j % 2 ^ 40
  have eX : X = S (List.range N) fun j => x j * (2 ^ 40) ^ j := num_digits (2 ^ 40) N X hX
  have eY : Y = S (List.range N) fun j => y j * (2 ^ 40) ^ j := num_digits (2 ^ 40) N Y hY
  have e1 : SB - Y = S (List.range N) fun j => (2 ^ 39 - 1 - y j) * (2 ^ 40) ^ j := by
    apply Nat.sub_eq_of_eq_add
    rw [hS]; unfold dgN
    conv => rhs; rw [eY]
    rw [← S_add]
    apply S_congr; intro j hj
    rw [← Nat.add_mul]; congr 1
    have := bY j (List.mem_range.1 hj)
    show 2 ^ 39 - 1 = 2 ^ 39 - 1 - y j + y j
    have : y j < 2 ^ 39 := this
    omega
  have e2 : X + (SB - Y) = S (List.range N) fun j => (if j < N then x j + (2 ^ 39 - 1 - y j) else 0) * (2 ^ 40) ^ j := by
    rw [e1]
    conv => lhs; rw [eX]
    rw [← S_add]
    apply S_congr; intro j hj
    rw [ite_eq_left (List.mem_range.1 hj), Nat.add_mul]
  have h4 := small_dig h3 hj
  rw [e2, digits_range _ _ (fun j => by
    split
    · rename_i h; have : x j < 2 ^ 39 := bx j h; omega
    · decide) N j, ite_eq_left hj, ite_eq_left hj] at h4
  have : x j < 2 ^ 39 := bx j hj
  have : y j < 2 ^ 39 := bY j hj
  show x j ≤ y j
  omega

/-! ## The check -/

/-- The inner lists are not too long and the numbers not too large. -/
noncomputable def okL (WL : L4) : Bool :=
  and (Nat.ble WL.length 5) (WL.all fun a => and (Nat.ble a.length 5) (a.all fun b => and (Nat.ble b.length 5) (b.all fun g => and (Nat.ble g.length 9)
    (g.all fun x => Nat.blt x (Nat.pow 2 92160)))))

noncomputable def chkM (SB TP : Nat) (WL : L4) (a : Nat) : Bool :=
  (List.range 5).all fun b => (List.range 5).all fun g => (List.range 9).all fun h =>
    let Y := lk WL a b g h
    let Y0 := Nat.shiftRight Y 5760
    let Y1 := Nat.shiftRight Y 360
    and (and (leD SB TP (lk WL (Nat.succ a) b g h) Y0) (leD SB TP (lk WL a (Nat.succ b) g h) Y1))
      (and (leD SB TP (lk WL a b (Nat.succ g) h) Y0) (leD SB TP (lk WL a b g (Nat.succ h)) Y1))

theorem nth_mem {α : Type} (l : List α) (d : α) (i : Nat) : nth l d i = d ∧ l.length ≤ i ∨ nth l d i ∈ l ∧ i < l.length := by
  induction l generalizing i with
  | nil => exact .inl ⟨rfl, Nat.zero_le _⟩
  | cons x l ih =>
    cases i with
    | zero => exact .inr ⟨List.mem_cons_self, by simp⟩
    | succ i =>
      rw [nth_succ]
      rcases ih i with h | h
      · exact .inl ⟨h.1, by simpa using h.2⟩
      · exact .inr ⟨List.mem_cons_of_mem _ h.1, by simpa using h.2⟩

theorem lk_ok {WL : L4} (h : okL WL = true) (a b g k : Nat) : lk WL a b g k < (2 ^ 40) ^ 2304 ∧ (¬ (a < 5 ∧ b < 5 ∧ g < 5 ∧ k < 9) → lk WL a b g k = 0) := by
  have hp : 0 < (2 ^ 40) ^ 2304 := Nat.pow_pos (by decide)
  have h : (Nat.ble WL.length 5 && WL.all fun a => (Nat.ble a.length 5 && a.all fun b => (Nat.ble b.length 5 && b.all fun g => (Nat.ble g.length 9 &&
    g.all fun x => Nat.blt x (2 ^ 92160))))) = true := h
  rw [Bool.and_eq_true] at h
  have l1 := Nat.le_of_ble_eq_true h.1
  unfold lk
  rcases nth_mem WL [] a with ⟨e, _⟩ | ⟨m, n1⟩
  · rw [e]; exact ⟨hp, fun _ => rfl⟩
  have h := List.all_eq_true.1 h.2 _ m
  rw [Bool.and_eq_true] at h
  have l2 := Nat.le_of_ble_eq_true h.1
  rcases nth_mem (nth WL [] a) [] b with ⟨e, _⟩ | ⟨m, n2⟩
  · rw [e]; exact ⟨hp, fun _ => rfl⟩
  have h := List.all_eq_true.1 h.2 _ m
  rw [Bool.and_eq_true] at h
  have l3 := Nat.le_of_ble_eq_true h.1
  rcases nth_mem (nth (nth WL [] a) [] b) [] g with ⟨e, _⟩ | ⟨m, n3⟩
  · rw [e]; exact ⟨hp, fun _ => rfl⟩
  have h := List.all_eq_true.1 h.2 _ m
  rw [Bool.and_eq_true] at h
  have l4 := Nat.le_of_ble_eq_true h.1
  rcases nth_mem (nth (nth (nth WL [] a) [] b) [] g) 0 k with ⟨e, _⟩ | ⟨m, n4⟩
  · rw [e]; exact ⟨hp, fun _ => rfl⟩
  have h := List.all_eq_true.1 h.2 _ m
  refine ⟨?_, fun hn => absurd ⟨by omega, by omega, by omega, by omega⟩ hn⟩
  rw [← Nat.pow_mul]
  rw [Nat.blt_eq] at h; exact h

section
variable {WL : L4} {SB TP : Nat} (hS : SB = dgN 2304 (2 ^ 39 - 1)) (hT : TP = dgN 2304 (2 ^ 39)) (hL : okL WL = true) (hM : ∀ a < 5, chkM SB TP WL a = true)
include hS hT hL hM

omit hL hM in
/-- One digit. -/
theorem raw_le {X Y δ x0 x1 y0 y1 E : Nat} (hX : X < (2 ^ 40) ^ 2304) (hY : Y < (2 ^ 40) ^ 2304) (h : leD SB TP X (Nat.shiftRight Y (360 * δ)) = true)
    (hδ : 16 * y0 + y1 = 16 * x0 + x1 + δ) (hx : 16 * x0 + x1 < 256) (hE : E ≤ 8) :
    Nat.mod (Nat.shiftRight X (Nat.add (Nat.mul 360 (Nat.add (Nat.mul 16 x0) x1)) (Nat.mul 40 E))) 1099511627776 ≤
      Nat.mod (Nat.shiftRight Y (Nat.add (Nat.mul 360 (Nat.add (Nat.mul 16 y0) y1)) (Nat.mul 40 E))) 1099511627776 := by
  have h1 := leD_ok hS hT hX (Nat.lt_of_le_of_lt (by show Y >>> _ ≤ Y; exact Nat.shiftRight_le _ _) hY) h (j := 9 * (16 * x0 + x1) + E) (by omega)
  have e : ∀ (Z u : Nat), Z >>> (360 * u + 40 * E) % 2 ^ 40 = Z / (2 ^ 40) ^ (9 * u + E) % 2 ^ 40 := by
    intro Z u
    rw [Nat.shiftRight_eq_div_pow, ← Nat.pow_mul]
    exact congrArg (fun k => Z / 2 ^ k % 2 ^ 40) (by omega)
  show X >>> (360 * (16 * x0 + x1) + 40 * E) % 2 ^ 40 ≤ Y >>> (360 * (16 * y0 + y1) + 40 * E) % 2 ^ 40
  rw [e, e, hδ]
  refine Nat.le_trans h1 (Nat.le_of_eq ?_)
  show Y >>> (360 * δ) / _ % _ = _
  rw [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add]
  exact congrArg (fun k => Y / 2 ^ k % 2 ^ 40) (by omega)

theorem tb_mono {K μ a b g h x0 x1 E : Nat} :
    tbW WL K μ (a + 1) b g h x0 x1 E ≤ tbW WL K μ a b g h (x0 + 1) x1 E ∧ tbW WL K μ a (b + 1) g h x0 x1 E ≤ tbW WL K μ a b g h x0 (x1 + 1) E ∧
    tbW WL K μ a b (g + 1) h x0 x1 E ≤ tbW WL K μ a b g h (x0 + 1) x1 E ∧ tbW WL K μ a b g (h + 1) x0 x1 E ≤ tbW WL K μ a b g h x0 (x1 + 1) E := by
  -- the size and the conditions are the same on both sides
  have key : ∀ a' b' g' h' y0 y1, a' + b' + g' + h' + x0 + x1 = a + b + g + h + y0 + y1 →
      (a + b + g + h + x0 + x1 ≤ 14 → E ≤ 8 → Nat.mod (Nat.shiftRight (lk WL a' b' g' h') (Nat.add (Nat.mul 360 (Nat.add (Nat.mul 16 x0) x1)) (Nat.mul 40 E))) 1099511627776 ≤
        Nat.mod (Nat.shiftRight (lk WL a b g h) (Nat.add (Nat.mul 360 (Nat.add (Nat.mul 16 y0) y1)) (Nat.mul 40 E))) 1099511627776) →
      a + b + g + h + y0 + y1 = a + b + g + h + x0 + x1 + 1 →
      tbW WL K μ a' b' g' h' x0 x1 E ≤ tbW WL K μ a b g h y0 y1 E := by
    intro a' b' g' h' y0 y1 e1 e2 e3
    unfold tbW
    simp only
    have e4 : Nat.add a' (Nat.add b' (Nat.add g' (Nat.add h' (Nat.add x0 x1)))) = Nat.add a (Nat.add b (Nat.add g (Nat.add h (Nat.add y0 y1)))) := by
      show a' + (b' + (g' + (h' + (x0 + x1)))) = a + (b + (g + (h + (y0 + y1)))); omega
    rw [e4]
    cases hc : and (Nat.ble (Nat.add (Nat.add a (Nat.add b (Nat.add g (Nat.add h (Nat.add y0 y1))))) μ) (Nat.add E 7)) (Nat.ble E 8) with
    | false => exact Nat.le_refl _
    | true =>
      have hc : (Nat.ble (a + (b + (g + (h + (y0 + y1)))) + μ) (E + 7) && Nat.ble E 8) = true := hc
      rw [Bool.and_eq_true] at hc
      have c1 := Nat.le_of_ble_eq_true hc.1
      have c2 := Nat.le_of_ble_eq_true hc.2
      show mn _ _ ≤ mn _ _
      rw [mn_eq, mn_eq]
      have := e2 (by omega) c2
      omega
  have chk : a < 5 → b < 5 → g < 5 → h < 9 → _ := fun h1 h2 h3 h4 =>
    List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 (hM a h1) b (List.mem_range.2 h2)) g (List.mem_range.2 h3)) h (List.mem_range.2 h4)
  have out : ∀ a' b' g' h' y0 y1, a ≤ a' → b ≤ b' → g ≤ g' → h ≤ h' → ¬ (a < 5 ∧ b < 5 ∧ g < 5 ∧ h < 9) →
      Nat.mod (Nat.shiftRight (lk WL a' b' g' h') (Nat.add (Nat.mul 360 (Nat.add (Nat.mul 16 x0) x1)) (Nat.mul 40 E))) 1099511627776 ≤
        Nat.mod (Nat.shiftRight (lk WL a b g h) (Nat.add (Nat.mul 360 (Nat.add (Nat.mul 16 y0) y1)) (Nat.mul 40 E))) 1099511627776 := by
    intro a' b' g' h' y0 y1 q1 q2 q3 q4 hn
    rw [(lk_ok hL a' b' g' h').2 (by omega)]
    show (0 >>> _) % _ ≤ _
    rw [Nat.zero_shiftRight, Nat.zero_mod]; exact Nat.zero_le _
  refine ⟨key _ _ _ _ _ _ (by omega) (fun hs hE => ?_) (by omega), key _ _ _ _ _ _ (by omega) (fun hs hE => ?_) (by omega),
    key _ _ _ _ _ _ (by omega) (fun hs hE => ?_) (by omega), key _ _ _ _ _ _ (by omega) (fun hs hE => ?_) (by omega)⟩ <;>
  by_cases hn : a < 5 ∧ b < 5 ∧ g < 5 ∧ h < 9
  all_goals first
    | exact out _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) hn
    | (have c := chk hn.1 hn.2.1 hn.2.2.1 hn.2.2.2
       simp only [Bool.and_eq_true] at c
       obtain ⟨⟨c1, c2⟩, c3, c4⟩ := c
       first
         | exact raw_le hS hT (δ := 16) (lk_ok hL _ _ _ _).1 (lk_ok hL _ _ _ _).1 c1 (by omega) (by omega) hE
         | exact raw_le hS hT (δ := 1) (lk_ok hL _ _ _ _).1 (lk_ok hL _ _ _ _).1 c2 (by omega) (by omega) hE
         | exact raw_le hS hT (δ := 16) (lk_ok hL _ _ _ _).1 (lk_ok hL _ _ _ _).1 c3 (by omega) (by omega) hE
         | exact raw_le hS hT (δ := 1) (lk_ok hL _ _ _ _).1 (lk_ok hL _ _ _ _).1 c4 (by omega) (by omega) hE)

theorem wokW (K μ : Nat) : Wok (wt (tbW WL K μ)) where
  perm := fun E _ _ h => wt_perm _ E h
  p3 := by
    intro E X x c
    unfold wt
    simp only [List.count_cons]
    generalize X.count (.o, true) = a
    generalize X.count (.o, false) = b
    generalize X.count (.g, true) = g
    generalize X.count (.h, false) = h
    generalize X.count (.n, true) = p
    generalize X.count (.h, true) = q
    generalize X.count (.n, false) = r
    generalize X.count (.g, false) = s
    have m := tb_mono hS hT hL hM (K := K) (μ := μ) (a := a) (b := b) (g := g) (h := h) (x0 := p + q) (x1 := r + s) (E := E)
    cases x <;> cases c <;> simp
    · rw [show r + 1 + s = r + s + 1 by omega]; exact m.2.1
    · rw [show p + 1 + q = p + q + 1 by omega]; exact m.1
    · rw [show r + 1 + s = r + (s + 1) by omega]; exact Nat.le_refl _
    · rw [show p + 1 + q = p + q + 1 by omega]; exact m.2.2.1
    · rw [show r + 1 + s = r + s + 1 by omega]; exact m.2.2.2
    · rw [show p + 1 + q = p + (q + 1) by omega]; exact Nat.le_refl _

end

end Chess.R5.T.Ex
