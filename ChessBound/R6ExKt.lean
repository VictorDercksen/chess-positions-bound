import ChessBound.R6ExCmp
import ChessBound.R6ExBv
/-!
# Exact constants: the nodes of the table

`node_ok`: a node is correct if its number is, and its five neighbours for one more man of `D` are correct (or missing because there are too many men).
`mkT s t` writes all nodes for `t` officers of the set `s` with their proofs.
-/

namespace Chess.R5.T.Ex
open Count
set_option linter.constructorNameAsVariable false
set_option exponentiation.threshold 1000000
set_option maxRecDepth 100000

/-! ## The sum for a node, shorter form

As `Uc` of `R6ExUc`, but `D` and `e` only run where the first factor can be positive, and a missing entry counts as a number that is too large. -/

theorem bl_zero {q r n d l d0 d1 e : Nat} (h : q ≤ 1 ∧ r ≤ 2 ∧ n ≤ 2 ∧ d ≤ 1 ∧ l ≤ 1) (hD : d0 + d1 ≤ 15) (h1 : e + 7 < d0 + d1 + (q + r + n + d + l)) :
    bl q r n d l d0 d1 e = 0 := by
  have hl : (List.replicate d0 ((.n : Fl), true) ++ List.replicate d1 ((.n : Fl), false)).length = d0 + d1 := by simp
  have h2 := bs_large h (fun _ => 1) (List.replicate d0 ((.n : Fl), true) ++ List.replicate d1 ((.n : Fl), false)) (M := e) (by rw [hl]; exact h1)
  rw [bs_GF h e _ _ (by rw [hl]; exact hD), S_range_succ] at h2
  unfold bl
  omega

abbrev BPP : Nat := 1458000

noncomputable def ovB (o : Option Nat) : Nat := Option.rec (Nat.shiftLeft 1 BPP) (fun v => v) o
noncomputable def utB (b : Nat) (o : Option Nat) : Nat := Nat.rec 0 (fun _ _ => Nat.mul b (ovB o)) b

noncomputable def UcB (BV : List (List Vt)) (TZ : List (List (List (Option Nat)))) (κ : Ky) : Nat :=
  let s := Nat.add κ.q (Nat.add κ.r (Nat.add κ.n (Nat.add κ.d κ.l)))
  Sr (List.range (mn 16 (Nat.sub (Nat.add κ.M 8) s))) fun D => rg (Nat.sub (Nat.add D s) 7) (Nat.succ κ.M) fun e => Sr (List.range (Nat.succ D)) fun d0 =>
    utB (bd BV κ d0 (Nat.sub D d0) e) (gT TZ d0 (Nat.sub D d0) (mn κ.A (Nat.sub κ.C e)))

noncomputable def okB (BV : List (List Vt)) (TZ : List (List (List (Option Nat)))) (κ : Ky) (u : Nat) : Bool :=
  and (Nat.beq (Nat.shiftRight u BPP) 0) (Nat.beq (UcB BV TZ κ) u)

theorem S_ge {α : Type} {l : List α} {a : α} (h : a ∈ l) (f : α → Nat) : f a ≤ S l f := by
  induction l with
  | nil => cases h
  | cons x l ih =>
    rw [S_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih h) (Nat.le_add_left _ _)

theorem UcB_ok {BV : List (List Vt)} {TZ : List (List (List (Option Nat)))} {tb : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat}
    (hB : ∀ d0 < 16, chkB1 BV d0 = true) {κ : Ky} (hT : TZok tb κ.t TZ) (hκ : okb κ = true) {u : Nat}
    (h : okB BV TZ κ u = true) : u = Vs (vd (wt tb) [] κ) := by
  have hκ' := hκ
  unfold okb at hκ
  simp only [Bool.and_eq_true] at hκ
  obtain ⟨h1, h2, h3, h4, h5, h6, _⟩ := hκ
  have ok : κ.q ≤ 1 ∧ κ.r ≤ 2 ∧ κ.n ≤ 2 ∧ κ.d ≤ 1 ∧ κ.l ≤ 1 := ⟨Nat.le_of_ble_eq_true h1, Nat.le_of_ble_eq_true h2, Nat.le_of_ble_eq_true h3,
    Nat.le_of_ble_eq_true h4, Nat.le_of_ble_eq_true h5⟩
  have h : (Nat.beq (u >>> BPP) 0 && Nat.beq (UcB BV TZ κ) u) = true := h
  rw [Bool.and_eq_true, beq_iff, beq_iff] at h
  obtain ⟨hu, h⟩ := h
  have hu : u < 2 ^ BPP := by
    rw [Nat.shiftRight_eq_div_pow] at hu
    rcases Nat.lt_or_ge u (2 ^ BPP) with h | h
    · exact h
    · have := Nat.div_pos h (Nat.pow_pos (by decide)); omega
  -- the terms as functions of `D, d0, e`
  let b : Nat → Nat → Nat → Nat := fun D d0 e => bl κ.q κ.r κ.n κ.d κ.l d0 (D - d0) e
  let o : Nat → Nat → Nat → Option Nat := fun D d0 e => gT TZ d0 (D - d0) (min κ.A (κ.C - e))
  have e1 : ∀ φ : Nat → Option Nat → Nat, (∀ o, φ 0 o = 0) → (S (List.range 16) fun D => S (List.range (κ.M + 1)) fun e => S (List.range (D + 1)) fun d0 => φ (b D d0 e) (o D d0 e)) =
      let s := Nat.add κ.q (Nat.add κ.r (Nat.add κ.n (Nat.add κ.d κ.l)))
      Sr (List.range (mn 16 (Nat.sub (Nat.add κ.M 8) s))) fun D => rg (Nat.sub (Nat.add D s) 7) (Nat.succ κ.M) fun e => Sr (List.range (Nat.succ D)) fun d0 =>
        φ (bd BV κ d0 (Nat.sub D d0) e) (gT TZ d0 (Nat.sub D d0) (mn κ.A (Nat.sub κ.C e))) := by
    intro φ hφ
    simp only
    rw [Sr_eq, mn_eq, ← S_ite_range 16 _ (Nat.min_le_left _ _)]
    apply S_congr; intro D hD
    rw [List.mem_range] at hD
    have hs : Nat.add κ.q (Nat.add κ.r (Nat.add κ.n (Nat.add κ.d κ.l))) = κ.q + κ.r + κ.n + κ.d + κ.l := by
      show κ.q + (κ.r + (κ.n + (κ.d + κ.l))) = _; omega
    rw [hs]
    have z : ∀ e d0, d0 < D + 1 → e + 7 < D + (κ.q + κ.r + κ.n + κ.d + κ.l) → φ (b D d0 e) (o D d0 e) = 0 := by
      intro e d0 hd he
      show φ (bl _ _ _ _ _ d0 (D - d0) e) _ = 0
      rw [bl_zero ok (by omega) (by omega), hφ]
    by_cases hc : D < min 16 (Nat.sub (Nat.add κ.M 8) (κ.q + κ.r + κ.n + κ.d + κ.l))
    · rw [ite_eq_left hc, rg_eq (n := κ.M + 1) (Nat.le_refl _)]
      apply S_congr; intro e he
      rw [List.mem_range] at he
      by_cases h7 : e + 7 < D + (κ.q + κ.r + κ.n + κ.d + κ.l)
      · rw [ite_eq_right (by show ¬ (D + (κ.q + κ.r + κ.n + κ.d + κ.l) - 7 ≤ e ∧ _); omega)]
        apply S_eq_zero; intro d0 hd; exact z e d0 (List.mem_range.1 hd) h7
      · rw [ite_eq_left (by show D + (κ.q + κ.r + κ.n + κ.d + κ.l) - 7 ≤ e ∧ e < κ.M + 1; omega), Sr_eq]
        apply S_congr; intro d0 hd
        rw [List.mem_range] at hd
        rw [mn_eq]
        have hb : bd BV κ d0 (Nat.sub D d0) e = b D d0 e := gB_ok hB (by show d0 + (D - d0) < 16; omega) ok.1 ok.2.1 ok.2.2.1 ok.2.2.2.1 ok.2.2.2.2 e
        rw [hb]; rfl
    · rw [ite_eq_right hc]
      apply S_eq_zero; intro e he
      rw [List.mem_range] at he
      apply S_eq_zero; intro d0 hd
      refine z e d0 (List.mem_range.1 hd) ?_
      have hc : ¬ D < min 16 (κ.M + 8 - (κ.q + κ.r + κ.n + κ.d + κ.l)) := hc
      omega
  have e2 : UcB BV TZ κ = S (List.range 16) fun D => S (List.range (κ.M + 1)) fun e => S (List.range (D + 1)) fun d0 => utB (b D d0 e) (o D d0 e) :=
    (e1 utB fun _ => rfl).symm
  -- no entry is missing
  have hs : ∀ D < 16, ∀ e < κ.M + 1, ∀ d0 < D + 1, 0 < b D d0 e → (o D d0 e).isSome = true := by
    intro D hD e he d0 hd hb
    cases ho : o D d0 e with
    | some v => rfl
    | none =>
      exfalso
      have g1 := S_ge (List.mem_range.2 hd) fun d0 => utB (b D d0 e) (o D d0 e)
      have g2 := S_ge (List.mem_range.2 he) fun e => S (List.range (D + 1)) fun d0 => utB (b D d0 e) (o D d0 e)
      have g3 := S_ge (List.mem_range.2 hD) fun D => S (List.range (κ.M + 1)) fun e => S (List.range (D + 1)) fun d0 => utB (b D d0 e) (o D d0 e)
      have g4 : utB (b D d0 e) (o D d0 e) ≤ S (List.range 16) fun D => S (List.range (κ.M + 1)) fun e => S (List.range (D + 1)) fun d0 => utB (b D d0 e) (o D d0 e) := Nat.le_trans g1 (Nat.le_trans g2 g3)
      rw [← e2, h, ho] at g4
      obtain ⟨m, hm⟩ : ∃ m, b D d0 e = m + 1 := ⟨b D d0 e - 1, by omega⟩
      rw [hm] at g4
      have g5 : (m + 1) * (1 <<< BPP) ≤ u := g4
      rw [Nat.one_shiftLeft] at g5
      have := Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos m)) g5
      omega
  -- so the sum is `Uc`
  refine Uc_ok hB hT hκ' ?_
  show (Us BV TZ κ && Nat.beq (Uc BV TZ κ) u) = true
  have hbd : ∀ D < 16, ∀ d0 < D + 1, ∀ e, bd BV κ d0 (Nat.sub D d0) e = b D d0 e := fun D hD d0 hd e =>
    gB_ok hB (by show d0 + (D - d0) < 16; omega) ok.1 ok.2.1 ok.2.2.1 ok.2.2.2.1 ok.2.2.2.2 e
  rw [Bool.and_eq_true, beq_iff]
  constructor
  · unfold Us
    rw [List.all_eq_true]; intro D hD
    rw [List.all_eq_true]; intro d0 hd
    rw [List.all_eq_true]; intro e he
    rw [List.mem_range] at hD
    have hd := List.mem_range.1 hd
    have he := List.mem_range.1 he
    rw [hbd D hD d0 hd, mn_eq]
    have := hs D hD e he d0 hd
    show us (b D d0 e) (o D d0 e) = true
    generalize b D d0 e = x at this ⊢
    cases x with
    | zero => rfl
    | succ x =>
      have := this (Nat.succ_pos x)
      cases ho : o D d0 e with
      | none => rw [ho] at this; cases this
      | some v => rfl
  · rw [← h, e2]
    unfold Uc
    simp only [Sr_eq]
    apply S_congr; intro D hD
    rw [S_comm]
    apply S_congr; intro e he
    apply S_congr; intro d0 hd
    rw [List.mem_range] at hD
    have hd := List.mem_range.1 hd
    have he := List.mem_range.1 he
    rw [hbd D hD d0 hd, mn_eq]
    have := hs D hD e he d0 hd
    show ut (b D d0 e) (o D d0 e) = utB (b D d0 e) (o D d0 e)
    generalize b D d0 e = x at this ⊢
    cases x with
    | zero => rfl
    | succ x =>
      have := this (Nat.succ_pos x)
      cases ho : o D d0 e with
      | none => rw [ho] at this; cases this
      | some v => rfl

/-! ## The entries `T0v`, shorter form: `u ≥ b0 + b1` -/

noncomputable def T0w (pw : Nat → Nat → Nat → Nat → Nat → Nat → Nat) (t d0 d1 E : Nat) : Nat :=
  rg 0 (Nat.succ t) fun F0 => Nat.shiftLeft (rg (Nat.sub d0 F0) (mn (Nat.succ d0) 9) fun b0 => Sr (List.range (mn (Nat.succ d1) 13)) fun b1 =>
    rg (Nat.add b0 b1) (mn 17 (Nat.sub (Nat.succ t) (Nat.add F0 (Nat.sub d1 b1)))) fun u =>
      Nat.mul (Nat.mul (chF F0 (Nat.sub d0 b0)) (chF (Nat.sub (Nat.sub t u) F0) (Nat.sub d1 b1)))
        (pw u b0 b1 (Nat.sub F0 (Nat.sub d0 b0)) (Nat.sub (Nat.sub (Nat.sub t u) F0) (Nat.sub d1 b1)) E)) (Nat.mul sh F0)

theorem T0w_eq {pw : Nat → Nat → Nat → Nat → Nat → Nat → Nat} (h : ∀ u b0 b1 x0 x1 E, u < b0 + b1 → pw u b0 b1 x0 x1 E = 0) (t d0 d1 E : Nat) :
    T0w pw t d0 d1 E = T0v pw t d0 d1 E := by
  unfold T0w T0v
  congr 1; funext F0
  congr 1
  congr 1; funext b0
  congr 1; funext b1
  rw [rg_eq (Nat.le_refl _), rg_eq (Nat.le_refl _)]
  apply S_congr; intro u _
  by_cases h1 : b0 + b1 ≤ u
  · congr 1
    exact propext ⟨fun h2 => ⟨Nat.zero_le _, h2.2⟩, fun h2 => ⟨h1, h2.2⟩⟩
  · rw [ite_eq_right (fun h2 => h1 h2.1), h _ _ _ _ _ _ (by omega)]
    split <;> rfl

/-! ## Entries without classes at `M`'s king -/

/-- The packed letters `PL` are those of the table. -/
def PLok (tb : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat) (PL : List (List (List (List (List Nat))))) : Prop :=
  ∀ u < 17, ∀ b0 < 9, ∀ b1 < 13, ∀ x0 x1 E, E < 9 → pwl2 PL u b0 b1 x0 x1 E = PW tb (Iu u) b0 b1 x0 x1 E

noncomputable def chkZ (PL : List (List (List (List (List Nat))))) (t d0 d1 E z : Nat) : Bool :=
  and (Nat.ble t 26) (and (Nat.ble E 8) (Nat.beq (T0w (pwl2 PL) t d0 d1 E) z))

theorem z_ok {tb : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat} {PL : List (List (List (List (List Nat))))} (hP : PLok tb PL) {t d0 d1 E z : Nat}
    (h : chkZ PL t d0 d1 E z = true) : z = Vs (vT tb t d0 d1 E) := by
  have h : (Nat.ble t 26 && (Nat.ble E 8 && Nat.beq (T0w (pwl2 PL) t d0 d1 E) z)) = true := h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  have hE := Nat.le_of_ble_eq_true h.2.1
  rw [← (beq_iff _ _).1 h.2.2, T0w_eq fun u b0 b1 x0 x1 E h1 => by
    unfold pwl2
    rw [show Nat.ble (Nat.add b0 b1) u = false by rw [Bool.eq_false_iff]; intro h2; have : b0 + b1 ≤ u := Nat.le_of_ble_eq_true h2; omega]; rfl]
  exact T0v_ok tb okIs_ok (Nat.le_of_ble_eq_true h.1) d0 d1 E fun u hu b0 h0 b1 h1 x0 x1 => hP u hu b0 h0 b1 h1 x0 x1 E (by omega)

def A1 (P : Nat → Nat → Prop) : Nat → List (Option Nat) → Prop
  | _, [] => True
  | k, o :: l => (match o with | none => True | some v => P k v) ∧ A1 P (k + 1) l

def A2 (P : Nat → Nat → Nat → Prop) : Nat → List (List (Option Nat)) → Prop
  | _, [] => True
  | k, o :: l => A1 (P k) 0 o ∧ A2 P (k + 1) l

def A3 (P : Nat → Nat → Nat → Nat → Prop) : Nat → List (List (List (Option Nat))) → Prop
  | _, [] => True
  | k, o :: l => A2 (P k) 0 o ∧ A3 P (k + 1) l

theorem A1_ok {P : Nat → Nat → Prop} (l : List (Option Nat)) : ∀ k, A1 P k l → ∀ i v, nth l none i = some v → P (k + i) v := by
  induction l with
  | nil => intro k _ i v h; cases h
  | cons o l ih =>
    intro k h i v hv
    cases i with
    | zero => rw [nth_zero] at hv; subst hv; exact h.1
    | succ i => rw [nth_succ] at hv; have := ih (k + 1) h.2 i v hv; rwa [show k + 1 + i = k + (i + 1) by omega] at this

theorem A2_ok {P : Nat → Nat → Nat → Prop} (l : List (List (Option Nat))) : ∀ k, A2 P k l → ∀ i j v, nth (nth l [] i) none j = some v → P (k + i) j v := by
  induction l with
  | nil => intro k _ i j v h; cases h
  | cons o l ih =>
    intro k h i j v hv
    cases i with
    | zero => rw [nth_zero] at hv; have := A1_ok o 0 h.1 j v hv; rwa [Nat.zero_add] at this
    | succ i => rw [nth_succ] at hv; have := ih (k + 1) h.2 i j v hv; rwa [show k + 1 + i = k + (i + 1) by omega] at this

theorem A3_ok {P : Nat → Nat → Nat → Nat → Prop} (l : List (List (List (Option Nat)))) : ∀ k, A3 P k l → ∀ i j m v,
    nth (nth (nth l [] i) [] j) none m = some v → P (k + i) j m v := by
  induction l with
  | nil => intro k _ i j m v h; cases h
  | cons o l ih =>
    intro k h i j m v hv
    cases i with
    | zero => rw [nth_zero] at hv; have := A2_ok o 0 h.1 j m v hv; rwa [Nat.zero_add] at this
    | succ i => rw [nth_succ] at hv; have := ih (k + 1) h.2 i j m v hv; rwa [show k + 1 + i = k + (i + 1) by omega] at this

/-- What a list `TZ` has to satisfy. -/
def ZP (tb : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat) (t d0 d1 E v : Nat) : Prop := v = Vs (vT tb t d0 d1 E)

theorem TZ_of {tb : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat} {t : Nat} {TZ : List (List (List (Option Nat)))} (h : A3 (ZP tb t) 0 TZ) : TZok tb t TZ := by
  intro d0 d1 E v hv
  have := A3_ok TZ 0 h d0 d1 E v hv
  rwa [Nat.zero_add] at this

/-! ## Nodes -/

/-- A neighbour is correct or missing. -/
def Kid (w : Nat → List Cc → Nat) (T μ : Nat) (k : Kt) (o : Option Ky) : Prop :=
  match nrmO μ o with | none => k = .dead | some κ' => KtOk w T k (some κ')

noncomputable def okK (κ : Ky) (T : Nat) : Bool := and (okb κ) (Nat.ble κ.t T)

theorem node_ok {WL : L4} {K μ T u : Nat} {r q n b0 b1 : Kt} {TZ : List (List (List (Option Nat)))} (κ : Ky)
    (hT : TZok (tbW WL K μ) κ.t TZ) (hκ : okK κ T = true) (h : okB BV TZ κ u = true)
    (h1 : Kid (wt (tbW WL K μ)) T μ r (κ.add .rook true)) (h2 : Kid (wt (tbW WL K μ)) T μ q (κ.add .queen true))
    (h3 : Kid (wt (tbW WL K μ)) T μ n (κ.add .knight true)) (h4 : Kid (wt (tbW WL K μ)) T μ b0 (κ.add .bishop true))
    (h5 : Kid (wt (tbW WL K μ)) T μ b1 (κ.add .bishop false)) : KtOk (wt (tbW WL K μ)) T (.node u r q n b0 b1) (some κ) := by
  have hκ : (okb κ && Nat.ble κ.t T) = true := hκ
  rw [Bool.and_eq_true] at hκ
  have hb := hκ.1
  unfold okb at hb
  simp only [Bool.and_eq_true] at hb
  obtain ⟨a1, a2, a3, a4, a5, _, a7⟩ := hb
  have ok : κ.ok := ⟨Nat.le_of_ble_eq_true a1, Nat.le_of_ble_eq_true a2, Nat.le_of_ble_eq_true a3, Nat.le_of_ble_eq_true a4, Nat.le_of_ble_eq_true a5⟩
  have hM := Nat.le_of_ble_eq_true a7
  have hw : ∀ E X, E + 7 < X.length + μ → wt (tbW WL K μ) E X = 0 := wtW_zero
  exact KtOk.node κ (UcB_ok BV_ok hT hκ.1 h) ok (Nat.le_of_ble_eq_true hκ.2) (kid_ok hw ok hM h1) (kid_ok hw ok hM h2) (kid_ok hw ok hM h3)
    (kid_ok hw ok hM h4) (kid_ok hw ok hM h5)

/-! ## The generator -/

open Lean Elab Command

def onT : Expr := mkApp (mkConst ``Option [0]) natE
def noneE : Expr := mkApp (mkConst ``Option.none [0]) natE
def someE (e : Expr) : Expr := mkApp2 (mkConst ``Option.some [0]) natE e

def kyE (k : Key) : Expr :=
  match k.st with
  | [q, r, n, d, l] => mkAppN (mkConst ``Ky.mk) #[mkRawNatLit k.t, mkRawNatLit q, mkRawNatLit r, mkRawNatLit n, mkRawNatLit d, mkRawNatLit l, mkRawNatLit k.A, mkRawNatLit k.M, mkRawNatLit k.C]
  | _ => mkConst ``Ky.mk

/-- Proof of `P 0 l_0 ∧ P 1 l_1 ∧ ...`; `mk` gives proposition and proof of an entry. -/
def andE (l : List (Expr × Expr)) : Expr × Expr :=
  l.foldr (fun (p, h) (q, g) => (mkApp2 (mkConst ``And) p q, mkApp4 (mkConst ``And.intro) p q h g)) (mkConst ``True, mkConst ``True.intro)

/-- All nodes for `t` officers. -/
elab "mkT " s:str T:num t:num : command => do
  let s := s.getString; let t := t.getNat
  let D := setD s
  let keys := (allKeys D.μ)[t]!
  if keys.size = 0 then return
  let B := mkBV
  let P ← getPL s
  let PLe := mkConst (nmS s "PL")
  let tbE := mkConst (nmS s "tb")
  -- entries without classes at `M`'s king
  let us := keys.map (uTerms B)
  let mut Z : Std.HashMap (Nat × Nat × Nat) Nat := {}
  for u in us do for (_, d0, d1, E) in u do
    if !Z.contains (d0, d1, E) then
      let z := mkT0 P t d0 d1 E
      Z := Z.insert (d0, d1, E) z
      let nm := zN s t d0 d1 E
      constN nm (mkRawNatLit z) natE
      let args := #[mkRawNatLit t, mkRawNatLit d0, mkRawNatLit d1, mkRawNatLit E]
      let pf := mkAppN (mkConst ``z_ok) (#[tbE, PLe, mkConst (nmS s "PL_ok")] ++ args ++ #[mkConst nm, rflT])
      thmN (nm ++ `ok) (mkAppN (mkConst ``ZP) (#[tbE] ++ args ++ #[mkConst nm])) pf
  let zero := noneE
  let mut l3 : List (Expr × Expr) := []
  let mut e3 : List Expr := []
  let P0 := mkApp2 (mkConst ``ZP) tbE (mkRawNatLit t)
  for d0 in [0:t+1] do
    let mut l2 : List (Expr × Expr) := []
    let mut e2 : List Expr := []
    for d1 in [0:16 - d0] do
      let mut l1 : List (Expr × Expr) := []
      let mut e1 : List Expr := []
      for E in [0:9] do
        if Z.contains (d0, d1, E) then
          let nm := zN s t d0 d1 E
          e1 := e1 ++ [someE (mkConst nm)]
          l1 := l1 ++ [(mkAppN P0 #[mkRawNatLit d0, mkRawNatLit d1, mkRawNatLit E, mkConst nm], mkConst (nm ++ `ok))]
        else
          e1 := e1 ++ [zero]; l1 := l1 ++ [(mkConst ``True, mkConst ``True.intro)]
      e2 := e2 ++ [lE onT e1]; l2 := l2 ++ [andE l1]
    e3 := e3 ++ [lE (lT onT) e2]; l3 := l3 ++ [andE l2]
  let TZ := nmS s s!"TZ{t}"
  constN TZ (lE (lT (lT onT)) e3) (lT (lT (lT onT)))
  thmN (TZ ++ `ok) (mkApp3 (mkConst ``TZok) tbE (mkRawNatLit t) (mkConst TZ)) (mkApp4 (mkConst ``TZ_of) tbE (mkRawNatLit t) (mkConst TZ) (andE l3).2)
  -- nodes
  for (k, u) in keys.zip us do
    let mut x := 0
    for (b, d0, d1, E) in u do x := x + b * Z.getD (d0, d1, E) 0
    let ch := ((List.range 5).map (k.add D.μ)).toArray
    let ce := ch.map fun | none => mkConst ``Kt.dead | some c => mkConst (c.name s)
    let cp := ch.map fun | none => mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Kt) (mkConst ``Kt.dead) | some c => mkConst (c.name s ++ `ok)
    let un := k.name s ++ `u
    constN un (mkRawNatLit x) natE
    constN (k.name s) (mkAppN (mkConst ``Kt.node) (#[mkConst un] ++ ce)) (mkConst ``Kt)
    let hd := #[mkConst (nmS s "WL"), mkRawNatLit D.K, mkRawNatLit D.μ, T.getNat |> mkRawNatLit]
    let ty := mkAppN (mkConst ``KtOk) #[mkApp (mkConst ``wt) tbE, mkRawNatLit T.getNat, mkConst (k.name s), mkApp2 (mkConst ``Option.some [0]) (mkConst ``Ky) (kyE k)]
    thmN (k.name s ++ `ok) ty (mkAppN (mkConst ``node_ok) (hd ++ #[mkConst un] ++ ce ++ #[mkConst TZ, kyE k, mkConst (TZ ++ `ok), rflT, rflT] ++ cp))

end Chess.R5.T.Ex
