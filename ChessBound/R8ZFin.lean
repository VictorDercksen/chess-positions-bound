import ChessBound.R8Fin
import ChessBound.R8ZEnd
import ChessBound.R8ZRg
/-!
# No officer of `M` attacks `D`'s king: `TableS0` from the rows (as `R8Fin`, empty list of marked men)
-/

namespace Chess.R5.T.Typ.Cg
open Count Cf
set_option linter.constructorNameAsVariable false
set_option exponentiation.threshold 1000000
set_option maxRecDepth 100000

theorem hX_le (tm : Nat) {td n : Nat} (hd : td < 6) (hn : n < 27) : R8.h0N tm td n ≤ R8.hB0N tm td n := fac_mono (F := R8.hX) (B := R8.hXB) (by decide +kernel) tm hd hn

theorem tpZ : Tp (liftK (cfP cmZ)) (liftK wf) := tp_ok p0Z monoZ fAZ tb.p2

/-- Everything that the data modules prove for the set `Z`. -/
structure DZ (WZ : Ex.L4) : Prop where
  c : Rows tlX cZ
  d : Rows tlE dZ
  w : Ex.Wt (Ex.wt (Ex.tbW WZ 1 0)) 26
  o : Ex.Wok (Ex.wt (Ex.tbW WZ 1 0))
  s : ∀ u < 17, ∀ F < 16 - u, ∀ fd < F + 1, Ex.chkS2 WZ 1 Ex.tyZ u F fd = true
  r : Exs (Ex.wt (Ex.tbW WZ 1 0)) 26 0 Ex.L2 Ex.prZ

theorem okT_Z : okT 16 ([] : List (List Kind)) = true := by decide +kernel
theorem tyZ_ok : ∀ t ∈ Ex.tyZ, okT 16 t.1 = true ∧ 1 * S (pi t.1) (fun _ => 1) ≤ t.2 * 1 ∧ t.1.length = 0 := by decide +kernel

theorem z_good {WZ : Ex.L4} (D : DZ WZ) {tm td : Nat} (htm : tm < 6) (htd : td < 6) {l : List Of} {c : Bool} {a b f : Nat}
    (hF : R6.Few6 tm td l) (hC : R6.Col6E c l) (h30 : l.length + a + b ≤ 30) (ha : a ≤ 8) (hb : b ≤ 8)
    (hfa : f ≤ a) (hfb : f ≤ b) (hg : R6.dbl6 l ≤ R6.fre6 l) :
    R6.NN2 a b f l [] * (2 ^ 20 * 512 ^ l.length) ≤ (if R6.badC l = true then R8.hB0N tm td l.length else R8.h0N tm td l.length) * R8.d2N td l.length a b f * R6.wt62 l := by
  have hcol : ∀ m ∈ ([] : List R6.Mark), R6.mkCol c m := fun m hm => by cases hm
  have cf : ∀ {tl : TL} {ex : Bool} {fac : List (List (List Nat))} (_ : ∀ n < 27, chkTl tl ex n = true) (_ : Rows tl ⟨cmZ, 0, 1, 1, 64, wo2, wh2, fac⟩)
      (_ : exB l.length a b f = ex), R6.NN2 a b f l [] * (2 ^ 20 * 512 ^ l.length) ≤
        ((fac.getD (R6.grp6 tm) []).getD td []).getD l.length 0 * R8.d2N td l.length a b f * R6.wt62 l := by
    intro tl ex fac htl rZ hex
    have h := s2_cert (mk := []) htm htd hF hC hcol h30 ha hb hfa hfb (num := 1) (den := 1) (sc := 1) (r := 1) (tys := tyZ) (μ := 0) (N := 16) htl p0Z monoZ tpZ rfl rZ sAZ
      List.mem_cons_self okT_Z hg hex
    simp only [Nat.one_mul, List.length_nil, Nat.add_zero] at h
    exact Nat.le_trans h (Nat.le_of_eq (by ac_rfl))
  by_cases hx : exB l.length a b f = true
  · by_cases hbC : R6.badC l = true
    · rw [ite_eq_left hbC]; exact cf tlE_all D.d hx
    · rw [ite_eq_right hbC]
      have hbC : R6.badC l = false := by simpa using hbC
      have h := s2_ex (mk := []) htm htd hF hC hcol h30 ha hb hfa hfb (P := Ex.prZ) (N := 16) (sc := 1) (r := 1) (tys := Ex.tyZ) rfl rfl D.w D.o rfl D.s D.r
        List.mem_cons_self tyZ_ok hbC hx
      rw [show Ex.prZ.den = 1 from rfl, show Ex.prZ.num = 1 from rfl] at h
      simp only [Nat.one_mul, Nat.mul_one, List.length_nil, Nat.add_zero] at h
      exact h
  · have h2 := cf tlX_all D.c (by simpa using hx)
    by_cases hbC : R6.badC l = true
    · rw [ite_eq_left hbC]
      by_cases hn : l.length < 27
      · exact Nat.le_trans h2 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (hX_le tm htd hn)))
      · rw [fN_large (F := R8.hX) (by decide) tm htd (by omega)] at h2
        rw [Nat.zero_mul, Nat.zero_mul] at h2; exact Nat.le_trans h2 (Nat.zero_le _)
    · rw [ite_eq_right hbC]; exact h2

theorem z_all {WZ : Ex.L4} (D : DZ WZ) {lo hi : Nat} (hhi : hi ≤ 6) : R8.TableS0 lo hi := by
  intro tm htm td htd _ l c a b f hF hC h30 ha hb hfa hfb
  have htd : td < 6 := by omega
  by_cases hg : R6.dbl6 l ≤ R6.fre6 l
  · have h := z_good D htm htd hF hC h30 ha hb hfa hfb hg
    rw [show R6.bad6 l = 0 from ite_eq_left hg]
    refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.mul_le_mul_right 16 h)
    ac_rfl
  · rw [show R6.bad6 l = 2 ^ (R6.dbl6 l - R6.fre6 l) from ite_eq_right hg, ite_eq_left (badC_of hg)]
    obtain ⟨h1, h2, h3, h4⟩ := drp_ok (R6.dbl6 l - R6.fre6 l) l (Nat.sub_le _ _) R6.wM R6.wD2 49 (fun c => by cases c <;> decide)
    have h := z_good D htm htd (h1.few hF) (colE h1 hC) (by rw [h1.len]; exact h30) ha hb hfa hfb (by omega)
    rw [h1.len] at h
    have hf : (if R6.badC (drp (R6.dbl6 l - R6.fre6 l) l) = true then R8.hB0N tm td l.length else R8.h0N tm td l.length) ≤ R8.hB0N tm td l.length := by
      split
      · exact Nat.le_refl _
      · by_cases hn : l.length < 27
        · exact hX_le tm htd hn
        · unfold R8.h0N; rw [fN_large (F := R8.hX) (by decide) tm htd (by omega)]; exact Nat.zero_le _
    have h := Nat.le_trans h (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hf))
    have := comb (s := 16) (h1.NN2 a b f []) h h4 (bad_num2 _ (by omega)) (Nat.pow_pos (by decide))
    refine Nat.le_trans (Nat.le_of_eq ?_) this
    ac_rfl

end Chess.R5.T.Typ.Cg
