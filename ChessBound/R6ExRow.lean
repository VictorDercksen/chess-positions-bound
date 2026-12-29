import ChessBound.R6ExKt
import ChessBound.R6ExMono
import ChessBound.R6IfaceE
/-!
# Exact constants: all rows for one tuple, and what they prove

A row belongs to the class vector `(a, b, g, h)` at `M`'s king (`c`: color of its square) and to a node `k` for all `t` officers.
-/

namespace Chess.R5.T.Ex
open Count
set_option linter.constructorNameAsVariable false
set_option exponentiation.threshold 1000000
set_option maxRecDepth 100000

/-! ## Data used by the rows -/

/-- Lists `jl` by color (0: `true`), `a`, `b`, `g`, `h`. -/
noncomputable def jt (JT : List (List (List (List (List (List Cc)))))) (c a b g h : Nat) : List Cc := nth (nth (nth (nth (nth JT [] c) [] a) [] b) [] g) [] h

def cb (c : Nat) : Bool := Nat.beq c 0

def JTok (JT : List (List (List (List (List (List Cc)))))) : Prop := ∀ c < 2, ∀ a < 5, ∀ b < 5, a + b < 5 → ∀ g < 5, ∀ h < 9, jt JT c a b g h = jl (cb c) a b g h

/-- Limits for one type of `D`'s king. -/
structure Lm where
  V : Nat
  Sb : Nat
  Tp : Nat

noncomputable def Lm.v (x : Lm) : Nat := Lm.rec (fun a _ _ => a) x
noncomputable def Lm.s (x : Lm) : Nat := Lm.rec (fun _ a _ => a) x
noncomputable def Lm.t (x : Lm) : Nat := Lm.rec (fun _ _ a => a) x

noncomputable def lmZ : Lm := ⟨0, 0, 0⟩

def LMok (q : Nat → Nat × Nat × Nat) (LL : List Lm) : Prop := ∀ td < 6, (nth LL lmZ td).v = repl (dsum (Vd (q td) td)) ∧
  (nth LL lmZ td).s = repl (dsum (Sb1 td)) ∧ (nth LL lmZ td).t = repl (dsum (Tp1 td)) ∧ ((q td).1 ≤ (q td).2.2 ∧ (q td).2.1 ≤ (q td).2.2 ∧ 0 < (q td).2.2)

def MLok (ML : List Mc) : Prop := ∀ r < 27, McOk (nth ML .nil r) r

/-! ## The row -/

/-- Smallest group of types of `M`'s king that allows the vector. -/
noncomputable def gj (o g h : Nat) : Nat :=
  Bool.rec (Bool.rec 2 1 (and (Nat.ble o 3) (and (Nat.ble g 2) (Nat.ble h 4)))) 0 (and (Nat.ble o 2) (and (Nat.ble g 1) (Nat.ble h 2)))

noncomputable def ff (F : List (List (List Nat))) (g td n : Nat) : Nat := nth (nth (nth F [] g) [] td) 0 n

/-- Smallest factor for the groups from `g0` on. -/
noncomputable def fmn (F : List (List (List Nat))) (g0 td n : Nat) : Nat :=
  Nat.rec (mn (ff F 0 td n) (mn (ff F 1 td n) (ff F 2 td n))) (fun g _ => Nat.rec (mn (ff F 1 td n) (ff F 2 td n)) (fun _ _ => ff F 2 td n) g) g0

/-- Parameters of a set: factors, `num / den` between the unit of the table and the statement. -/
structure Pr where
  F : List (List (List Nat))
  μ : Nat
  num : Nat
  den : Nat

noncomputable def ckTd (LL : List Lm) (P : Pr) (n cE cI g0 w w8 R td : Nat) : Bool :=
  cmpR (nth LL lmZ td).v (nth LL lmZ td).s (nth LL lmZ td).t
    (Nat.div (Nat.mul (Nat.mul (Nat.mul (fmn P.F g0 td n) (Bool.rec cI cE (Nat.blt td 3))) P.num) w) (Nat.mul w8 (Nat.mul P.den 70368744177664))) R

noncomputable def ckJ (JT : List (List (List (List (List (List Cc)))))) (ML : List Mc) (LL : List Lm) (P : Pr) (k : Kt) (t cE cI c a b g h : Nat) : Bool :=
  (List.range 6).all fun td => ckTd LL P (Nat.add t P.μ) cE cI (gj (Nat.add a b) g h) (Nat.mul (Nat.pow 6 (Nat.add (Nat.add a b) g)) (Nat.pow 7 h))
    (Nat.pow 8 (Nat.add (Nat.add (Nat.add a b) g) h)) (RR (jt JT c a b g h) k (nth ML .nil (Nat.sub t (Nat.add (Nat.add (Nat.add a b) g) h)))) td

/-- All rows with given `c, a, b`. -/
noncomputable def ckB (JT : List (List (List (List (List (List Cc)))))) (ML : List Mc) (LL : List Lm) (P : Pr) (k : Kt) (t cE cI c a b : Nat) : Bool :=
  (List.range 5).all fun g => (List.range 9).all fun h =>
    Bool.rec (ckJ JT ML LL P k t cE cI c a b g h) true (Nat.blt t (Nat.add (Nat.add (Nat.add a b) g) h))

section
variable {JT : List (List (List (List (List (List Cc)))))} {ML : List Mc} {LL : List Lm} {P : Pr} {q : Nat → Nat × Nat × Nat} {w : Nat → List Cc → Nat} {T : Nat}

theorem gj_le {o g h tm : Nat} (htm : tm < 6) (h1 : o ≤ R6.lim6 tm .o) (h2 : g ≤ R6.lim6 tm .g) (h3 : h ≤ R6.lim6 tm .h) : gj o g h ≤ R6.grp6 tm := by
  have e : gj o g h = if o ≤ 2 ∧ g ≤ 1 ∧ h ≤ 2 then 0 else if o ≤ 3 ∧ g ≤ 2 ∧ h ≤ 4 then 1 else 2 := by
    unfold gj
    have b1 : and (Nat.ble o 2) (and (Nat.ble g 1) (Nat.ble h 2)) = decide (o ≤ 2 ∧ g ≤ 1 ∧ h ≤ 2) := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq]
      show (Nat.ble o 2 && (Nat.ble g 1 && Nat.ble h 2)) = true ↔ _
      simp only [Bool.and_eq_true, Nat.ble_eq]
    have b2 : and (Nat.ble o 3) (and (Nat.ble g 2) (Nat.ble h 4)) = decide (o ≤ 3 ∧ g ≤ 2 ∧ h ≤ 4) := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq]
      show (Nat.ble o 3 && (Nat.ble g 2 && Nat.ble h 4)) = true ↔ _
      simp only [Bool.and_eq_true, Nat.ble_eq]
    rw [b1, b2]
    by_cases c1 : o ≤ 2 ∧ g ≤ 1 ∧ h ≤ 2
    · simp [c1]
    · by_cases c2 : o ≤ 3 ∧ g ≤ 2 ∧ h ≤ 4 <;> simp [c1, c2]
  rw [e]
  have : ∀ tm < 6, (R6.lim6 tm .o ≤ 2 ∧ R6.lim6 tm .g ≤ 1 ∧ R6.lim6 tm .h ≤ 2 ∨ 1 ≤ R6.grp6 tm) ∧
      (R6.lim6 tm .o ≤ 3 ∧ R6.lim6 tm .g ≤ 2 ∧ R6.lim6 tm .h ≤ 4 ∨ 2 ≤ R6.grp6 tm) := by decide
  obtain ⟨a1, a2⟩ := this tm htm
  split
  · exact Nat.zero_le _
  · split <;> omega

theorem fmn_le (F : List (List (List Nat))) {g0 g : Nat} (td n : Nat) (h : g0 ≤ g) (hg : g ≤ 2) : fmn F g0 td n ≤ ff F g td n := by
  unfold fmn
  match g0, g, h, hg with
  | 0, 0, _, _ => show mn _ (mn _ _) ≤ _; rw [mn_eq]; exact Nat.min_le_left _ _
  | 0, 1, _, _ => show mn _ (mn _ _) ≤ _; rw [mn_eq, mn_eq]; exact Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _)
  | 0, 2, _, _ => show mn _ (mn _ _) ≤ _; rw [mn_eq, mn_eq]; exact Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_right _ _)
  | 1, 1, _, _ => show mn _ _ ≤ _; rw [mn_eq]; exact Nat.min_le_left _ _
  | 1, 2, _, _ => show mn _ _ ≤ _; rw [mn_eq]; exact Nat.min_le_right _ _
  | 2, 2, _, _ => exact Nat.le_refl _
  | n + 3, g, h, hg => omega

/-- One digit of a row. -/
theorem ckB_ok (hJ : JTok JT) (hMl : MLok ML) (hLl : LMok q LL) (hw : Wt w T) (hT : T ≤ 26) {k : Kt} {κ : Ky} (hk : KtOk w T k (some κ)) (hκ : κ.t ≤ T)
    {cE cI c a b : Nat} (hc : c < 2) (ha : a < 5) (hb : b < 5) (hab : a + b < 5) (h : ckB JT ML LL P k κ.t cE cI c a b = true)
    {g h' : Nat} (hg : g < 5) (hh : h' < 9) {i : Iv} {F0 F1 : Nat} (hi : ∃ m < 675, iv m = i) (hs : a + b + g + h' + i.s + F0 + F1 = κ.t)
    {td : Nat} (htd : td < 6) (hal : alw td i = true) {gg : Nat} (h1 : gj (a + b) g h' ≤ gg) (h2 : gg ≤ 2) :
    NG w κ ((jl (cb c) a b g h').map oj ++ (il i ++ fl F0 F1)) * (P.den * 2 ^ 20 * 8 ^ (a + b + g + h') * (q td).2.2 ^ i.s) ≤
      ff P.F gg td (κ.t + P.μ) * (if td < 3 then cE else cI) * P.num * (6 ^ (a + b + g) * 7 ^ h') * ((q td).1 ^ (i.o0 + i.o1 + i.g) * (q td).2.1 ^ i.h) := by
  obtain ⟨m, hm, hi⟩ := hi
  have h3 := List.all_eq_true.1 (List.all_eq_true.1 h g (List.mem_range.2 hg)) h' (List.mem_range.2 hh)
  have e0 : Nat.blt κ.t (Nat.add (Nat.add (Nat.add a b) g) h') = false := by
    rw [Bool.eq_false_iff]; intro h4
    have : κ.t < a + b + g + h' := by rw [Nat.blt_eq] at h4; exact h4
    omega
  rw [e0] at h3
  have h4 := List.all_eq_true.1 h3 td (List.mem_range.2 htd)
  unfold ckTd at h4
  rw [hJ c hc a ha b hb hab g hg h' hh] at h4
  have hlen : (jl (cb c) a b g h').length = a + b + g + h' := by unfold jl; simp; omega
  have hsub : Nat.sub κ.t (Nat.add (Nat.add (Nat.add a b) g) h') = κ.t - (jl (cb c) a b g h').length := by rw [hlen]; rfl
  rw [hsub, RR_ok hw hT _ hk _ fun κ₁ e => by cases e; exact ⟨by omega, hMl _ (by omega)⟩] at h4
  obtain ⟨l1, l2, l3, l4⟩ := hLl td htd
  have hsb := il_len i
  have hp : 675 * F0 + m < PP := by show _ < 18225; omega
  have h5 := cmpR_ok l4 l1 l2 l3 (f := vdo w (jl (cb c) a b g h') (some κ)) (fun p => vd_lt' hw _ κ hκ p) h4 hp (by
    rw [show (675 * F0 + m) % 675 = m by omega, hi]; exact hal)
  rw [show (675 * F0 + m) % 675 = m by omega, hi] at h5
  have e1 : vdo w (jl (cb c) a b g h') (some κ) (675 * F0 + m) = NG w κ ((jl (cb c) a b g h').map oj ++ (il i ++ fl F0 F1)) := by
    show vd w _ κ _ = _
    unfold vd
    rw [show (675 * F0 + m) % 675 = m by omega, show (675 * F0 + m) / 675 = F0 by omega, hi, hlen, ite_eq_left (by omega)]
    rw [show κ.t - (a + b + g + h') - i.s - F0 = F1 by omega]
  rw [e1] at h5
  generalize NG w κ ((jl (cb c) a b g h').map oj ++ (il i ++ fl F0 F1)) = N at h5 ⊢
  -- the arithmetic
  have eV : Vd (q td) td i = (q td).1 ^ (i.o0 + i.o1 + i.g) * (q td).2.1 ^ i.h * 2 ^ 26 / (q td).2.2 ^ i.s := by
    unfold Vd; rw [hal]
    show (q td).1 ^ (i.o0 + (i.o1 + i.g)) * _ * _ / _ = _
    rw [Nat.add_assoc]; rfl
  rw [eV] at h5
  have eI : (Bool.rec cI cE (Nat.blt td 3) : Nat) = if td < 3 then cE else cI := by
    by_cases h6 : td < 3
    · rw [ite_eq_left h6, show Nat.blt td 3 = true by rw [Nat.blt_eq]; exact h6]
    · rw [ite_eq_right h6, show Nat.blt td 3 = false by rw [Bool.eq_false_iff]; intro h7; rw [Nat.blt_eq] at h7; exact h6 h7]
  rw [eI] at h5
  have hf := fmn_le P.F td (κ.t + P.μ) h1 h2
  have h5 : N ≤ fmn P.F (gj (a + b) g h') td (κ.t + P.μ) * (if td < 3 then cE else cI) * P.num * (6 ^ (a + b + g) * 7 ^ h') /
      (8 ^ (a + b + g + h') * (P.den * 2 ^ 46)) * ((q td).1 ^ (i.o0 + i.o1 + i.g) * (q td).2.1 ^ i.h * 2 ^ 26 / (q td).2.2 ^ i.s) := h5
  generalize fmn P.F (gj (a + b) g h') td (κ.t + P.μ) = f0 at h5 hf
  generalize ff P.F gg td (κ.t + P.μ) = f1 at hf ⊢
  generalize (if td < 3 then cE else cI) = cc at h5 ⊢
  generalize 6 ^ (a + b + g) * 7 ^ h' = w1 at h5 ⊢
  generalize 8 ^ (a + b + g + h') = w8 at h5 ⊢
  generalize (q td).1 ^ (i.o0 + i.o1 + i.g) * (q td).2.1 ^ i.h = wq at h5 ⊢
  generalize (q td).2.2 ^ i.s = dq at h5 ⊢
  have h6 : N * (w8 * (P.den * 2 ^ 46) * dq) ≤ f0 * cc * P.num * w1 * (wq * 2 ^ 26) := by
    refine Nat.le_trans (Nat.mul_le_mul_right _ h5) ?_
    refine Nat.le_trans (Nat.le_of_eq (Nat.mul_mul_mul_comm _ _ _ _)) ?_
    exact Nat.mul_le_mul (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)
  have h7 : N * (P.den * 2 ^ 20 * w8 * dq) * 2 ^ 26 ≤ f0 * cc * P.num * w1 * wq * 2 ^ 26 := by
    refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans h6 (Nat.le_of_eq ?_))
    · rw [show (2 : Nat) ^ 46 = 2 ^ 20 * 2 ^ 26 from rfl]
      generalize (2 : Nat) ^ 20 = z1; generalize (2 : Nat) ^ 26 = z2; ac_rfl
    · exact (Nat.mul_assoc _ _ _).symm
  refine Nat.le_trans (Nat.le_of_mul_le_mul_right h7 (Nat.pow_pos (by decide))) ?_
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hf)))

end

end Chess.R5.T.Ex
