import ChessBound.R6ExUc
/-!
# Exact constants, part 10: the table of the letters of `M`

`WL` (data) has one number for every class vector, digits of 40 bits for `x0, x1` (free officers of the two colors) and `E`. `tbW` reads it; the size and the
zeros for too many men are built in. `pwl` reads the packed form `PL`, checked by `chkPW`.
-/

namespace Chess.R5.T.Ex
open Count
set_option linter.constructorNameAsVariable false
set_option exponentiation.threshold 1000000
set_option maxRecDepth 100000

abbrev L4 := List (List (List (List Nat)))

noncomputable def lk (W : L4) (o0 o1 g h : Nat) : Nat := nth (nth (nth (nth W [] o0) [] o1) [] g) 0 h

/-- Letters of `M`: `μ` marked men are not in the list, at most `K` letterings for them. -/
noncomputable def tbW (WL : L4) (K μ o0 o1 g h x0 x1 E : Nat) : Nat :=
  let s := Nat.add o0 (Nat.add o1 (Nat.add g (Nat.add h (Nat.add x0 x1))))
  Bool.rec 0 (mn (Nat.mod (Nat.shiftRight (lk WL o0 o1 g h) (Nat.add (Nat.mul 360 (Nat.add (Nat.mul 16 x0) x1)) (Nat.mul 40 E))) 1099511627776)
    (Nat.mul K (Nat.pow 4 s))) (and (Nat.ble (Nat.add s μ) (Nat.add E 7)) (Nat.ble E 8))

section
variable {WL : L4} {K μ : Nat}

theorem tbW_lt (o0 o1 g h x0 x1 E : Nat) : tbW WL K μ o0 o1 g h x0 x1 E < 2 ^ 40 := by
  unfold tbW
  simp only
  cases and (Nat.ble (Nat.add (Nat.add o0 (Nat.add o1 (Nat.add g (Nat.add h (Nat.add x0 x1))))) μ) (Nat.add E 7)) (Nat.ble E 8) with
  | false => exact Nat.pow_pos (by decide)
  | true =>
    show mn _ _ < _
    rw [mn_eq]
    exact Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.mod_lt _ (by decide))

theorem tbW_zero {o0 o1 g h x0 x1 E : Nat} (h1 : E + 7 < o0 + o1 + g + h + x0 + x1 + μ) : tbW WL K μ o0 o1 g h x0 x1 E = 0 := by
  unfold tbW
  simp only
  have : Nat.ble (Nat.add (Nat.add o0 (Nat.add o1 (Nat.add g (Nat.add h (Nat.add x0 x1))))) μ) (Nat.add E 7) = false := by
    rw [Bool.eq_false_iff]; intro h2
    have h2 : o0 + (o1 + (g + (h + (x0 + x1)))) + μ ≤ E + 7 := Nat.le_of_ble_eq_true h2
    omega
  rw [this]; rfl

theorem tbW_le (o0 o1 g h x0 x1 E : Nat) : tbW WL K μ o0 o1 g h x0 x1 E ≤ K * 4 ^ (o0 + o1 + g + h + x0 + x1) := by
  unfold tbW
  simp only
  cases and (Nat.ble (Nat.add (Nat.add o0 (Nat.add o1 (Nat.add g (Nat.add h (Nat.add x0 x1))))) μ) (Nat.add E 7)) (Nat.ble E 8) with
  | false => exact Nat.zero_le _
  | true =>
    show mn _ _ ≤ _
    rw [mn_eq]
    refine Nat.le_trans (Nat.min_le_right _ _) (Nat.le_of_eq ?_)
    show K * 4 ^ (o0 + (o1 + (g + (h + (x0 + x1))))) = _
    congr 2; omega

theorem count_six (X : List Cc) : X.count (.o, true) + X.count (.o, false) + X.count (.g, true) + X.count (.h, false) + X.count (.n, true) + X.count (.n, false) +
    X.count (.g, false) + X.count (.h, true) = X.length := by
  induction X with
  | nil => rfl
  | cons x X ih =>
    simp only [List.count_cons, List.length_cons]
    obtain ⟨f, b⟩ := x
    cases f <;> cases b <;> simp <;> omega

theorem wtW (T : Nat) (hK : K * 8 ^ T < 2 ^ 79) : Wt (wt (tbW WL K μ)) T where
  perm := fun E _ _ h => wt_perm _ E h
  bd := ⟨K, hK, fun E X => by
    refine Nat.le_trans (tbW_le _ _ _ _ _ _ _) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) ?_))
    have := count_six X; omega⟩

theorem wtW_zero (E : Nat) (X : List Cc) (h : E + 7 < X.length + μ) : wt (tbW WL K μ) E X = 0 := by
  have := count_six X
  exact tbW_zero (by omega)

/-! ## The packed form -/

theorem PWi_congr {tb tb' : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat} {i : Iv} (h0 : i.o0 ≤ 4) (h1 : i.o1 ≤ 4) (h2 : i.g ≤ 4) (h3 : i.h ≤ 8)
    {x0 x1 E x0' x1' E' : Nat} (h : ∀ o0 ≤ 4, ∀ o1 ≤ 4, ∀ g ≤ 4, ∀ h ≤ 8, tb o0 o1 g h x0 x1 E = tb' o0 o1 g h x0' x1' E') (b0 b1 : Nat) :
    PWi tb i b0 b1 x0 x1 E = PWi tb' i b0 b1 x0' x1' E' := by
  rw [PWi_eq tb i h0 h1 h2 h3, PWi_eq tb' i h0 h1 h2 h3]
  apply S_congr; intro r1 _
  apply S_congr; intro r2 _
  apply S_congr; intro r3 _
  apply S_congr; intro r4 _
  rw [h _ (by omega) _ (by omega) _ (by omega) _ (by omega)]

/-- The numbers for one pair `x0, x1`, all `E` with base `Bx ^ Nb`. -/
noncomputable def wv (WL : L4) (K μ x0 x1 : Nat) : L4 :=
  (List.range 5).map fun o0 => (List.range 5).map fun o1 => (List.range 5).map fun g => (List.range 9).map fun h =>
    Sr (List.range 9) fun E => Nat.shiftLeft (tbW WL K μ o0 o1 g h x0 x1 E) (Nat.mul 6000 E)

theorem wv_ok {o0 o1 g h : Nat} (h0 : o0 ≤ 4) (h1 : o1 ≤ 4) (h2 : g ≤ 4) (h3 : h ≤ 8) (x0 x1 : Nat) :
    lk (wv WL K μ x0 x1) o0 o1 g h = tE (tbW WL K μ) (Bx ^ Nb) o0 o1 g h x0 x1 0 := by
  unfold lk wv tE
  rw [nth_map 5 o0 (by omega), nth_map 5 o1 (by omega), nth_map 5 g (by omega), nth_map 9 h (by omega), Sr_eq]
  apply S_congr; intro E _
  show _ <<< (6000 * E) = _
  rw [Nat.shiftLeft_eq, Bx_eq, ← Nat.pow_mul, ← Nat.pow_mul]
  exact congrArg (fun x => _ * 2 ^ x) (show 6000 * E = 80 * (75 * E) by omega)

/-- Starts and lengths of the blocks of `Is`. -/
abbrev psL : List Nat := [0, 1, 5, 15, 35, 70, 119, 180, 250, 325, 399, 470, 535, 590, 630, 656, 670]
abbrev cnL : List Nat := [1, 4, 10, 20, 35, 49, 61, 70, 75, 74, 71, 65, 55, 40, 26, 14, 5]

def okJ (JL : List (List (Nat × Iv))) (u : Nat) : Prop :=
  Iu u = (Jr (psL.getD u 0) (cnL.getD u 0)).map (fun x => (psL.getD u 0 + x.1, x.2)) ∧ JL.getD u [] = Jr (psL.getD u 0) (cnL.getD u 0) ∧
    cnL.getD u 0 ≤ Nb ∧ psL.getD u 0 + cnL.getD u 0 ≤ 675

instance (JL : List (List (Nat × Iv))) (u : Nat) : Decidable (okJ JL u) := by unfold okJ; infer_instance

/-- Numbers of the data for `x0, x1`: by `u`, `b0`, `b1`. -/
noncomputable def lk3 (P : List (List (List Nat))) (u b0 b1 : Nat) : Nat := nth (nth (nth P [] u) [] b0) 0 b1

noncomputable def pwl (PL : List (List (List (List (List Nat))))) (u b0 b1 x0 x1 E : Nat) : Nat :=
  pwr (lk3 (nth (nth PL [] x0) [] x1) u b0 b1) (nth psL 0 u) E

noncomputable def chkPW (WL : L4) (K μ : Nat) (JL : List (List (Nat × Iv))) (P : List (List (List Nat))) (x0 x1 : Nat) : Bool :=
  (List.range 17).all fun u => (List.range 9).all fun b0 => (List.range 13).all fun b1 =>
    Nat.beq (lk3 P u b0 b1) (PW (fun o0 o1 g h _ _ _ => lk (wv WL K μ x0 x1) o0 o1 g h) (nth JL [] u) b0 b1 0 0 0)

theorem pwr_zero (a E : Nat) : pwr 0 a E = 0 := by
  unfold pwr
  show (0 >>> _ % _) <<< _ = 0
  rw [Nat.zero_shiftRight, Nat.zero_mod, Nat.zero_shiftLeft]

theorem pwl_ok {JL : List (List (Nat × Iv))} {PL : List (List (List (List (List Nat))))} (ho : okIs = true) (hJ : ∀ u < 17, okJ JL u)
    (h : ∀ x0 x1, x0 + x1 < 16 → chkPW WL K μ JL (nth (nth PL [] x0) [] x1) x0 x1 = true)
    (hz : ∀ x0 x1, 16 ≤ x0 + x1 → nth (nth PL [] x0) [] x1 = []) {u b0 b1 : Nat} (hu : u < 17) (h0 : b0 < 9) (h1 : b1 < 13) (x0 x1 : Nat) {E : Nat} (hE : E < 9) :
    pwl PL u b0 b1 x0 x1 E = PW (tbW WL K μ) (Iu u) b0 b1 x0 x1 E := by
  obtain ⟨j1, j2, j3, j4⟩ := hJ u hu
  unfold pwl
  rw [nth_getD psL]
  have hiv : ∀ k < 675, (iv k).o0 ≤ 4 ∧ (iv k).o1 ≤ 4 ∧ (iv k).g ≤ 4 ∧ (iv k).h ≤ 8 := by
    intro k hk
    have := List.all_eq_true.1 ho k (List.mem_range.2 hk)
    simp only [Bool.and_eq_true] at this
    obtain ⟨_, _, _, a4, a5, a6, a7⟩ := this
    exact ⟨Nat.le_of_ble_eq_true a4, Nat.le_of_ble_eq_true a5, Nat.le_of_ble_eq_true a6, Nat.le_of_ble_eq_true a7⟩
  by_cases hx : x0 + x1 < 16
  · have h2 := (beq_iff _ _).1 (List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 (h x0 x1 hx) u (List.mem_range.2 hu)) b0 (List.mem_range.2 h0)) b1
      (List.mem_range.2 h1))
    rw [h2, nth_getD JL, j2]
    have e : PW (fun o0 o1 g h _ _ _ => lk (wv WL K μ x0 x1) o0 o1 g h) (Jr (psL.getD u 0) (cnL.getD u 0)) b0 b1 0 0 0 =
        PW (tE (tbW WL K μ) (Bx ^ Nb)) (Jr (psL.getD u 0) (cnL.getD u 0)) b0 b1 x0 x1 0 := by
      rw [PW_Jr, PW_Jr]
      apply S_congr; intro j hj
      rw [List.mem_range] at hj
      obtain ⟨a4, a5, a6, a7⟩ := hiv (psL.getD u 0 + j) (by omega)
      rw [PWi_congr a4 a5 a6 a7 (tb' := tE (tbW WL K μ) (Bx ^ Nb)) (x0' := x0) (x1' := x1) (E' := 0) fun o0 q0 o1 q1 g q2 h q3 => wv_ok q0 q1 q2 q3 x0 x1]
    rw [e]
    exact pw_eq _ ho tbW_lt j1 j3 j4 hE
  · rw [hz x0 x1 (by omega)]
    have e0 : lk3 [] u b0 b1 = 0 := rfl
    rw [e0, pwr_zero]
    symm
    rw [j1]
    unfold PW
    rw [Sr_eq, S_map]
    apply S_eq_zero; intro x hx2
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx2
    rw [List.mem_range] at hj
    obtain ⟨a4, a5, a6, a7⟩ := hiv (psL.getD u 0 + j) (by omega)
    show PWi (tbW WL K μ) (iv (psL.getD u 0 + j)) b0 b1 x0 x1 E * _ = 0
    rw [PWi_congr a4 a5 a6 a7 (tb' := fun _ _ _ _ _ _ _ => 0) (x0' := x0) (x1' := x1) (E' := E) fun o0 _ o1 _ g _ h _ => tbW_zero (by omega),
      PWi_eq _ _ a4 a5 a6 a7]
    simp only [Nat.mul_zero, ite_self, S_zero, Nat.zero_mul]

end

end Chess.R5.T.Ex
