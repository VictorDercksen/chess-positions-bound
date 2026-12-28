import ChessBound.R6ExTbd
/-!
# Exact constants, part 11: the table of the letters of `M` is large enough

As in `R5TableSideK` and `R6TabSide`, but the bound depends on the colors: `fd`, `F - fd` free men of the two colors and the classes `p`.
-/

namespace Chess.R5.T.Ex
open Count
set_option linter.constructorNameAsVariable false
set_option exponentiation.threshold 1000000

section
variable (tb : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat)

noncomputable def limA (fd fl : Nat) (p : Nat × Nat × Nat × Nat) (E : Nat) : Nat := tb p.1 p.2.1 p.2.2.1 p.2.2.2 fd fl E

/-- Bound for a type of pattern: `tb * r / sc`. -/
noncomputable def limC (r sc fd fl : Nat) (p : Nat × Nat × Nat × Nat) (E : Nat) : Nat :=
  Nat.div (Nat.mul (tb p.1 p.2.1 p.2.2.1 p.2.2.2 fd fl E) r) sc

/-- At most one attacker, `u` men with a class. -/
noncomputable def chkS1 (u : Nat) : Bool :=
  (List.range (16 - u)).all fun F => (List.range (F + 1)).all fun fd => chkP (limA tb fd (F - fd)) (pats 5 u) (Typ.Vv F fd u 1 0 0 0 0 0)

/-- Marked men of the kinds and with the factors of `tys`. -/
noncomputable def chkS2 (sc N : Nat) (tys : List (List (List Kind) × Nat)) (u : Nat) : Bool :=
  (List.range (N - u)).all fun F => (List.range (F + 1)).all fun fd => tys.all fun t =>
    chkP (limC tb t.2 sc fd (F - fd)) (pats 5 u) (Typ.vK t.1 (Typ.Vv F fd u))

variable {tb}

theorem wt_col0 {X : List Cc} (h1 : X.count (.g, false) = 0) (h2 : X.count (.h, true) = 0) (E : Nat) : wt tb E X =
    tb (X.count (.o, true)) (X.count (.o, false)) (X.count (.g, true)) (X.count (.h, false)) (X.count (.n, true)) (X.count (.n, false)) E := by
  unfold wt; rw [h1, h2]; rfl

theorem side1 (h : ∀ u < 17, chkS1 tb u = true) (L : List (Fl × Bool)) (h1 : L.count (.g, false) = 0) (h2 : L.count (.h, true) = 0)
    (ho : L.countP (fun x => decide (x.1 = .o)) ≤ 4) (hg : L.countP (fun x => decide (x.1 = .g)) ≤ 4)
    (hh : L.countP (fun x => decide (x.1 = .h)) ≤ 8) {E : Nat} (hE : E ≤ 8) : WW 1 E L ≤ wt tb E L := by
  by_cases hl : 16 ≤ L.length
  · rw [WW_large 1 E hE L hl]; exact Nat.zero_le _
  · have hlen := length_four L
    have c1 := count_two L .n
    have c2 := count_two L .o
    have c3 := count_two L .g
    have c4 := count_two L .h
    let u := L.count (.o, true) + L.count (.o, false) + L.count (.g, true) + L.count (.h, false)
    have h7 := List.all_eq_true.1 (List.all_eq_true.1 (h u (by omega)) (L.count (.n, true) + L.count (.n, false)) (List.mem_range.2 (by omega)))
      (L.count (.n, true)) (List.mem_range.2 (by omega))
    rw [show L.count (.n, true) + L.count (.n, false) - L.count (.n, true) = L.count (.n, false) by omega] at h7
    unfold Typ.Vv at h7
    rw [show L.count (.n, true) + L.count (.n, false) - L.count (.n, true) = L.count (.n, false) by omega,
      iter_PG (L.count (.n, true)) (.n, true) (iter_PG (L.count (.n, false)) (.n, false) ((getV_mkV _).trans (hor_ok true (pats 5 u)))) 1 0 0 0 0 0 (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega), List.map_map, List.map_map] at h7
    have h8 := chkP_ok _ 1 _ (pats 5 u) (fun p hp => by
      have := (beq_iff _ _).1 (List.mem_filter.1 hp).2
      simp only [Function.comp, List.length_append, List.length_replicate, flg, List.length_nil]
      omega) h7 (L.count (.o, true), L.count (.o, false), L.count (.g, true), L.count (.h, false))
      (mem_pats (by omega) (by omega) (by omega) (by omega) rfl) E (by omega)
    rw [WW_perm 1 E (canonL true L (by simpa using h1) h2), wt_col0 h1 h2]
    exact h8

theorem side2 {sc N r : Nat} {tys : List (List (List Kind) × Nat)} {K : List (List Kind)} (ht : (K, r) ∈ tys) (hK : Typ.okT N K = true)
    (h : ∀ u < 17, chkS2 tb sc N tys u = true) (L : List (Fl × Bool)) (h1 : L.count (.g, false) = 0) (h2 : L.count (.h, true) = 0)
    (ho : L.countP (fun x => decide (x.1 = .o)) ≤ 4) (hg : L.countP (fun x => decide (x.1 = .g)) ≤ 4)
    (hh : L.countP (fun x => decide (x.1 = .h)) ≤ 8) {E : Nat} (hE : E ≤ 8) : sc * Typ.WWm K E L ≤ r * wt tb E L := by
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
    have h7 := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 (h u (by omega)) (L.count (.n, true) + L.count (.n, false))
      (List.mem_range.2 (by omega))) (L.count (.n, true)) (List.mem_range.2 (by omega))) (K, r) ht
    simp only at h7
    rw [show L.count (.n, true) + L.count (.n, false) - L.count (.n, true) = L.count (.n, false) by omega] at h7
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
    rw [e9, wt_col0 h1 h2]
    refine Nat.le_trans (Nat.mul_le_mul_left _ h8) ?_
    unfold limC
    exact Nat.le_trans (Nat.mul_div_le _ _) (Nat.le_of_eq (Nat.mul_comm _ _))

end

end Chess.R5.T.Ex
