import ChessBound.R6FinT
import ChessBound.R8ZEnd
/-!
# Table of the pawn run: `TableP` from the rows (colour-free part of `R6FinT` with an empty list of marked men)
-/

namespace Chess.R5.T.Typ.Cf
open Count
set_option linter.constructorNameAsVariable false
set_option exponentiation.threshold 1000000
set_option maxRecDepth 100000

theorem tpZ : Tp (liftK (cfP cmZ)) (liftK wf) := tp_ok p0Z monoZ fAZ tb.p2
theorem okT_Z : okT 16 ([] : List (List Kind)) = true := by decide +kernel

theorem z_good (hX : Rows tlX cZ) (hE : Rows tlE cZ) {tm td : Nat} (htm : tm < 6) (htd : td < 6) {l : List Of} {c : Bool} {a b f : Nat}
    (hF : R6.Few6 tm td l) (hC : R6.Col6E c l) (h30 : l.length + a + b ≤ 30) (ha : a ≤ 8) (hb : b ≤ 8)
    (hfa : f ≤ a) (hfb : f ≤ b) (hg : R6.dbl6 l ≤ R6.fre6 l) :
    R6.NN2 a b f l [] * (2 ^ 20 * 512 ^ l.length) ≤ R8.hB0N tm td l.length * R6.c6N td l.length a b f * R6.wt62 l := by
  have hcol : ∀ m ∈ ([] : List R6.Mark), R6.mkCol c m := fun m hm => by cases hm
  have cf : ∀ {tl : TL} {ex : Bool} (_ : ∀ n < 27, chkTl tl ex n = true) (_ : Rows tl cZ) (_ : exB l.length a b f = ex),
      R6.NN2 a b f l [] * (2 ^ 20 * 512 ^ l.length) ≤ R8.hB0N tm td l.length * R6.c6N td l.length a b f * R6.wt62 l := by
    intro tl ex htl rZ hex
    have h := s2_cert (mk := []) htm htd hF hC hcol h30 ha hb hfa hfb (num := 1) (den := 1) (sc := 1) (r := 1) (tys := tyZ) (μ := 0) (N := 16) htl p0Z monoZ tpZ rfl rZ sAZ
      List.mem_cons_self okT_Z hg hex
    simp only [Nat.one_mul, List.length_nil, Nat.add_zero] at h
    exact Nat.le_trans h (Nat.le_of_eq (by unfold R8.hB0N; ac_rfl))
  by_cases hx : exB l.length a b f = true
  · exact cf tlE_all hE hx
  · exact cf tlX_all hX (by simpa using hx)

theorem z_all (hX : Rows tlX cZ) (hE : Rows tlE cZ) {lo hi : Nat} (hhi : hi ≤ 6) : R8.TableP lo hi := by
  intro tm htm td htd _ l c a b f hF hC h30 ha hb hfa hfb
  have htd : td < 6 := by omega
  by_cases hg : R6.dbl6 l ≤ R6.fre6 l
  · have h := z_good hX hE htm htd hF hC h30 ha hb hfa hfb hg
    rw [show R6.bad6 l = 0 from ite_eq_left hg]
    refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.mul_le_mul_right 16 h)
    ac_rfl
  · rw [show R6.bad6 l = 2 ^ (R6.dbl6 l - R6.fre6 l) from ite_eq_right hg]
    obtain ⟨h1, h2, h3, h4⟩ := drp_ok (R6.dbl6 l - R6.fre6 l) l (Nat.sub_le _ _) R6.wM R6.wD2 49 (fun c => by cases c <;> decide)
    have h := z_good hX hE htm htd (h1.few hF) (colE h1 hC) (by rw [h1.len]; exact h30) ha hb hfa hfb (by omega)
    rw [h1.len] at h
    have := comb (s := 16) (h1.NN2 a b f []) h h4 (bad_num2 _ (by omega)) (Nat.pow_pos (by decide))
    refine Nat.le_trans (Nat.le_of_eq ?_) this
    ac_rfl

end Chess.R5.T.Typ.Cf
