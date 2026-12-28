import ChessBound.R6ExTbd
/-!
# Exact constants, part 11: the table of the letters of `M` is large enough

As in `R5TableSideK` and `R6TabSide`, but the bound depends on the colors: `fd`, `F - fd` free men of the two colors and the classes `p`.
-/

namespace Chess.R5.T.Ex
open Count
set_option linter.constructorNameAsVariable false
set_option exponentiation.threshold 1000000

/-- The nine digits of `WL` for `fd, fl` free men. -/
noncomputable def rowW (WL : L4) (fd fl : Nat) (p : Nat × Nat × Nat × Nat) : Nat :=
  Nat.mod (Nat.shiftRight (lk WL p.1 p.2.1 p.2.2.1 p.2.2.2) (Nat.mul 360 (Nat.add (Nat.mul 16 fd) fl))) (Nat.pow 2 360)

noncomputable def limA (WL : L4) (fd fl : Nat) (p : Nat × Nat × Nat × Nat) (E : Nat) : Nat :=
  Nat.mod (Nat.shiftRight (rowW WL fd fl p) (Nat.mul 40 E)) 1099511627776

/-- Bound for a type of pattern: digit times `r / sc`. -/
noncomputable def limC (WL : L4) (r sc fd fl : Nat) (p : Nat × Nat × Nat × Nat) (E : Nat) : Nat := Nat.div (Nat.mul (limA WL fd fl p E) r) sc

/-- At most one attacker, `u` men with a class, `F` free men, `fd` of them of color 0. -/
noncomputable def chkS1 (WL : L4) (u F fd : Nat) : Bool := chkP (limA WL fd (Nat.sub F fd)) (pats 5 u) (Typ.Vv F fd u 1 0 0 0 0 0)

/-- Marked men of the kinds and with the factors of `tys`. -/
noncomputable def chkS2 (WL : L4) (sc : Nat) (tys : List (List (List Kind) × Nat)) (u F fd : Nat) : Bool :=
  tys.all fun t => chkP (limC WL t.2 sc fd (Nat.sub F fd)) (pats 5 u) (Typ.vK t.1 (Typ.Vv F fd u))

theorem limA_eq (WL : L4) (fd fl : Nat) (p : Nat × Nat × Nat × Nat) {E : Nat} (hE : E ≤ 8) : limA WL fd fl p E =
    Nat.mod (Nat.shiftRight (lk WL p.1 p.2.1 p.2.2.1 p.2.2.2) (Nat.add (Nat.mul 360 (Nat.add (Nat.mul 16 fd) fl)) (Nat.mul 40 E))) 1099511627776 := by
  unfold limA rowW
  generalize lk WL p.1 p.2.1 p.2.2.1 p.2.2.2 = x
  show (x >>> (360 * (16 * fd + fl)) % 2 ^ 360) >>> (40 * E) % 2 ^ 40 = x >>> (360 * (16 * fd + fl) + 40 * E) % 2 ^ 40
  rw [Nat.shiftRight_add]
  generalize x >>> (360 * (16 * fd + fl)) = y
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases h : i < 40
  · simp only [h, decide_true, Bool.true_and, show 40 * E + i < 360 by omega]
  · simp only [h, decide_false, Bool.false_and]

/-- `k` values of `F` from `F1` on. -/
noncomputable def allF (c : Nat → Nat → Bool) (F1 k : Nat) : Bool :=
  (List.range k).all fun i => (List.range (Nat.succ (Nat.add F1 i))).all fun fd => c (Nat.add F1 i) fd

theorem allF_ok {c : Nat → Nat → Bool} {F1 k : Nat} (h : allF c F1 k = true) {F : Nat} (h1 : F1 ≤ F) (h2 : F < F1 + k) {fd : Nat} (h3 : fd < F + 1) :
    c F fd = true := by
  have h4 := List.all_eq_true.1 h (F - F1) (List.mem_range.2 (by omega))
  have e : Nat.add F1 (F - F1) = F := by show F1 + (F - F1) = F; omega
  rw [e] at h4
  exact List.all_eq_true.1 h4 fd (List.mem_range.2 h3)

/-- Size and zeros of `tbW` follow from general bounds. -/
theorem le_tbW {WL : L4} {K μ x : Nat} (r : Nat) {a b g h fd fl E : Nat} (hE : E ≤ 8) (h1 : x ≤ r * limA WL fd fl (a, b, g, h) E)
    (h2 : x ≤ r * (K * 4 ^ (a + b + g + h + fd + fl)))
    (h3 : E + 7 < a + b + g + h + fd + fl + μ → x = 0) : x ≤ r * tbW WL K μ a b g h fd fl E := by
  by_cases h4 : E + 7 < a + b + g + h + fd + fl + μ
  · rw [h3 h4]; exact Nat.zero_le _
  · rw [limA_eq _ _ _ _ hE] at h1
    unfold tbW
    simp only
    have e1 : Nat.ble (Nat.add (Nat.add a (Nat.add b (Nat.add g (Nat.add h (Nat.add fd fl))))) μ) (Nat.add E 7) = true :=
      Nat.ble_eq_true_of_le (show a + (b + (g + (h + (fd + fl)))) + μ ≤ E + 7 by omega)
    have e2 : Nat.ble E 8 = true := Nat.ble_eq_true_of_le hE
    rw [e1, e2]
    show x ≤ r * mn _ _
    rw [mn_eq]
    have e3 : K * 4 ^ (a + b + g + h + fd + fl) = Nat.mul K (Nat.pow 4 (Nat.add a (Nat.add b (Nat.add g (Nat.add h (Nat.add fd fl)))))) := by
      show _ = K * 4 ^ (a + (b + (g + (h + (fd + fl)))))
      congr 2; omega
    rw [e3] at h2
    rcases Nat.le_total (Nat.mod (Nat.shiftRight (lk WL a b g h) (Nat.add (Nat.mul 360 (Nat.add (Nat.mul 16 fd) fl)) (Nat.mul 40 E))) 1099511627776)
      (Nat.mul K (Nat.pow 4 (Nat.add a (Nat.add b (Nat.add g (Nat.add h (Nat.add fd fl))))))) with h5 | h5
    · rw [Nat.min_eq_left h5]; exact h1
    · rw [Nat.min_eq_right h5]; exact h2

section
variable {WL : L4} {K₀ μ : Nat}

theorem wt_col0 {tb : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat} {X : List Cc} (h1 : X.count (.g, false) = 0) (h2 : X.count (.h, true) = 0) (E : Nat) : wt tb E X =
    tb (X.count (.o, true)) (X.count (.o, false)) (X.count (.g, true)) (X.count (.h, false)) (X.count (.n, true)) (X.count (.n, false)) E := by
  unfold wt; rw [h1, h2]; rfl

theorem WW_le_pow (c E : Nat) (L : List (Fl × Bool)) : WW c E L ≤ 4 ^ L.length := by
  unfold WW
  rw [← S_pi_K4 L]
  apply S_mono; intro u _; split <;> omega

theorem WW_small {E : Nat} (L : List (Fl × Bool)) (c : Nat) (h : E + 7 < L.length) : WW c E L = 0 := by
  unfold WW
  apply S_eq_zero; intro u hu
  apply ite_eq_right
  rintro ⟨_, h2⟩
  have h3 := (Typ.len_exS (L.zip u) fun y hy => Typ.pi_K4' L u hu _ (List.of_mem_zip hy).2).1
  have h4 : u.length = L.length := by simpa using length_of_mem_pi hu
  rw [List.length_zip, h4, Nat.min_self] at h3
  omega

theorem WWm_le_pow (K : List (List Kind)) (E : Nat) (L : List (Fl × Bool)) : Typ.WWm K E L ≤ S (pi K) (fun _ => 1) * 4 ^ L.length := by
  unfold Typ.WWm
  rw [← S_pi_K4 L, ← S_mul_left]
  apply S_mono; intro u _
  rw [Nat.mul_one]
  apply S_mono; intro κ _; split <;> omega

theorem WWm_small {K : List (List Kind)} (hK : Typ.okK K = true) {E : Nat} (L : List (Fl × Bool)) (h : E + 7 < L.length + K.length) : Typ.WWm K E L = 0 := by
  unfold Typ.WWm
  apply S_eq_zero; intro u hu
  apply S_eq_zero; intro κ hκ
  apply ite_eq_right
  rintro ⟨_, h2⟩
  have h3 := (Typ.len_exS _ (Typ.mm_mem (Typ.pi_K4 hK κ hκ) hu)).1
  rw [Typ.mm_len hκ hu] at h3
  omega

theorem side1 (h : ∀ u < 17, ∀ F < 16 - u, ∀ fd < F + 1, chkS1 WL u F fd = true) (L : List (Fl × Bool)) (h1 : L.count (.g, false) = 0) (h2 : L.count (.h, true) = 0)
    (ho : L.countP (fun x => decide (x.1 = .o)) ≤ 4) (hg : L.countP (fun x => decide (x.1 = .g)) ≤ 4)
    (hh : L.countP (fun x => decide (x.1 = .h)) ≤ 8) {E : Nat} (hE : E ≤ 8) : WW 1 E L ≤ wt (tbW WL 1 0) E L := by
  by_cases hl : 16 ≤ L.length
  · rw [WW_large 1 E hE L hl]; exact Nat.zero_le _
  · have hlen := length_four L
    have c1 := count_two L .n
    have c2 := count_two L .o
    have c3 := count_two L .g
    have c4 := count_two L .h
    let u := L.count (.o, true) + L.count (.o, false) + L.count (.g, true) + L.count (.h, false)
    have h7 := h u (by omega) (L.count (.n, true) + L.count (.n, false)) (by omega) (L.count (.n, true)) (by omega)
    unfold chkS1 at h7
    rw [show Nat.sub (L.count (.n, true) + L.count (.n, false)) (L.count (.n, true)) = L.count (.n, false) from Nat.add_sub_cancel_left _ _] at h7
    unfold Typ.Vv at h7
    rw [show L.count (.n, true) + L.count (.n, false) - L.count (.n, true) = L.count (.n, false) by omega,
      iter_PG (L.count (.n, true)) (.n, true) (iter_PG (L.count (.n, false)) (.n, false) ((getV_mkV _).trans (hor_ok true (pats 5 u)))) 1 0 0 0 0 0 (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega), List.map_map, List.map_map] at h7
    have h8 := chkP_ok _ 1 _ (pats 5 u) (fun p hp => by
      have := (beq_iff _ _).1 (List.mem_filter.1 hp).2
      simp only [Function.comp, List.length_append, List.length_replicate, flg, List.length_nil]
      omega) h7 (L.count (.o, true), L.count (.o, false), L.count (.g, true), L.count (.h, false))
      (mem_pats (by omega) (by omega) (by omega) (by omega) rfl) E (by omega)
    rw [wt_col0 h1 h2]
    have hn : L.length = L.count (.o, true) + L.count (.o, false) + L.count (.g, true) + L.count (.h, false) + L.count (.n, true) + L.count (.n, false) := by omega
    rw [← Nat.one_mul (tbW _ _ _ _ _ _ _ _ _ _)]
    refine le_tbW 1 hE ?_ (by rw [Nat.one_mul, Nat.one_mul, ← hn]; exact WW_le_pow 1 E L) fun h9 => WW_small L 1 (by omega)
    rw [WW_perm 1 E (canonL true L (by simpa using h1) h2), Nat.one_mul]
    exact h8

theorem side2 {sc N r : Nat} {tys : List (List (List Kind) × Nat)} {K : List (List Kind)} (ht : (K, r) ∈ tys) (hK : Typ.okT N K = true)
    (h : ∀ u < 17, ∀ F < N - u, ∀ fd < F + 1, chkS2 WL sc tys u F fd = true) (h0 : sc * S (pi K) (fun _ => 1) ≤ r * K₀) (hμ : K.length = μ) (L : List (Fl × Bool)) (h1 : L.count (.g, false) = 0) (h2 : L.count (.h, true) = 0)
    (ho : L.countP (fun x => decide (x.1 = .o)) ≤ 4) (hg : L.countP (fun x => decide (x.1 = .g)) ≤ 4)
    (hh : L.countP (fun x => decide (x.1 = .h)) ≤ 8) {E : Nat} (hE : E ≤ 8) : sc * Typ.WWm K E L ≤ r * wt (tbW WL K₀ μ) E L := by
  unfold Typ.okT at hK
  rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff, Nat.blt_eq] at hK
  obtain ⟨⟨hK, hN⟩, hS⟩ := hK
  by_cases hl : N ≤ L.length
  · rw [Typ.WWm_large hK hE L (by omega), Nat.mul_zero]; exact Nat.zero_le _
  · have hlen := length_four L
    have c1 := count_two L .n
    have c2 := count_two L .o
    have c3 := count_two L .g
    have c4 := count_two L .h
    let u := L.count (.o, true) + L.count (.o, false) + L.count (.g, true) + L.count (.h, false)
    have h7 := List.all_eq_true.1 (h u (by omega) (L.count (.n, true) + L.count (.n, false)) (by omega) (L.count (.n, true)) (by omega)) (K, r) ht
    simp only at h7
    rw [show Nat.sub (L.count (.n, true) + L.count (.n, false)) (L.count (.n, true)) = L.count (.n, false) from Nat.add_sub_cancel_left _ _] at h7
    unfold Typ.Vv at h7
    rw [show L.count (.n, true) + L.count (.n, false) - L.count (.n, true) = L.count (.n, false) by omega,
      Typ.vK_congr hK (iter_PG (L.count (.n, true)) (.n, true) (iter_PG (L.count (.n, false)) (.n, false) ((getV_mkV _).trans (hor_ok true (pats 5 u))))),
      Typ.vK_PG hK, List.map_map, List.map_map] at h7
    have h8 := Typ.chkP_ok' _ (Typ.WWm K) (fun L => Typ.vK K (GF L)) _ (pats 5 u) (fun p hp => by
      have := (beq_iff _ _).1 (List.mem_filter.1 hp).2
      have hle : K.length + (List.replicate (L.count (.n, true)) ((.n : Fl), true) ++ (List.replicate (L.count (.n, false)) ((.n : Fl), false) ++ flg true p)).length ≤ 15 := by
        simp only [List.length_append, List.length_replicate, flg, List.length_nil]; omega
      refine Typ.vK_digits hK _ hle (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) ?_)) hS)
      show (List.replicate (L.count (.n, true)) ((.n : Fl), true) ++ (List.replicate (L.count (.n, false)) ((.n : Fl), false) ++ flg true p)).length ≤ _
      omega) h7 (L.count (.o, true), L.count (.o, false), L.count (.g, true), L.count (.h, false))
      (mem_pats (by omega) (by omega) (by omega) (by omega) rfl) E (by omega)
    have hperm := canonL true L (by simpa using h1) h2
    have e9 : Typ.WWm K E L = Typ.WWm K E (List.replicate (L.count (.n, true)) (.n, true) ++ (List.replicate (L.count (.n, false)) (.n, false) ++
        flg true (L.count (.o, true), L.count (.o, false), L.count (.g, true), L.count (.h, false)))) := by
      unfold Typ.WWm
      exact S_word_perm K4 hperm (fun z => S (pi K) fun κ => if hc z ≤ 0 ∧ exS 0 0 0 0 0 (Typ.mm κ ++ z) ≤ E then 1 else 0) fun z z' hz => by
        apply S_congr; intro κ _
        rw [hc_perm hz, exS_perm _ _ _ _ _ (List.Perm.append_left (Typ.mm κ) hz)]
    rw [wt_col0 h1 h2]
    have hn : L.length = L.count (.o, true) + L.count (.o, false) + L.count (.g, true) + L.count (.h, false) + L.count (.n, true) + L.count (.n, false) := by omega
    refine le_tbW r hE ?_ ?_ fun h9 => by rw [WWm_small hK L (by omega), Nat.mul_zero]
    · rw [e9]
      refine Nat.le_trans (Nat.mul_le_mul_left _ h8) ?_
      unfold limC
      exact Nat.le_trans (Nat.mul_div_le _ _) (Nat.le_of_eq (Nat.mul_comm _ _))
    · refine Nat.le_trans (Nat.mul_le_mul_left _ (WWm_le_pow K E L)) ?_
      rw [← hn, ← Nat.mul_assoc, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ h0

end

end Chess.R5.T.Ex
