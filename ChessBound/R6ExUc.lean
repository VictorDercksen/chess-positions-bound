import ChessBound.R6ExLink
/-!
# Exact constants, part 9: check of the entries of the table

`BV` holds the generating functions of the free men of `D`, `TZ` the numbers `T0v` for one `t` (`none`: not in the data).
-/

namespace Chess.R5.T.Ex
open Count
set_option linter.constructorNameAsVariable false
set_option exponentiation.threshold 1000000
set_option maxRecDepth 100000

/-! ## Free men of `D` -/

noncomputable def gB (BV : List (List Vt)) (d0 d1 : Nat) : Fn := getV (nth (nth BV [] d0) [] d1)

noncomputable def chkB (BV : List (List Vt)) : Bool :=
  (List.range 16).all fun d0 => (List.range (16 - d0)).all fun d1 =>
    (List.range 2).all fun q => (List.range 3).all fun r => (List.range 3).all fun n => (List.range 2).all fun d => (List.range 2).all fun l =>
      Nat.beq (gB BV d0 d1 0 q r n d l) (getV (iterV d0 (.n, true) (iterV d1 (.n, false) (mkV fun _ _ _ _ _ _ => 1))) 0 q r n d l)

theorem gB_ok {BV : List (List Vt)} (h : chkB BV = true) {d0 d1 q r n d l : Nat} (hd : d0 + d1 < 16) (hq : q ≤ 1) (hr : r ≤ 2) (hn : n ≤ 2) (h4 : d ≤ 1)
    (h5 : l ≤ 1) (e : Nat) : Nat.mod (Nat.shiftRight (gB BV d0 d1 0 q r n d l) (Nat.mul 32 e)) xb = bl q r n d l d0 d1 e := by
  have h1 := List.all_eq_true.1 h d0 (List.mem_range.2 (by omega))
  have h1 := List.all_eq_true.1 h1 d1 (List.mem_range.2 (by omega))
  have h1 := List.all_eq_true.1 h1 q (List.mem_range.2 (by omega))
  have h1 := List.all_eq_true.1 h1 r (List.mem_range.2 (by omega))
  have h1 := List.all_eq_true.1 h1 n (List.mem_range.2 (by omega))
  have h1 := List.all_eq_true.1 h1 d (List.mem_range.2 (by omega))
  have h1 := List.all_eq_true.1 h1 l (List.mem_range.2 (by omega))
  rw [(beq_iff _ _).1 h1]
  have h0 : Req (getV (mkV fun _ _ _ _ _ _ => 1)) (GF []) := getV_mkV _
  have h2 := iter_GF d0 (.n, true) (iter_GF d1 (.n, false) h0)
  rw [List.append_nil] at h2
  rw [h2 0 q r n d l (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
  unfold bl
  show _ >>> (32 * e) % xb = _
  rw [Nat.shiftRight_eq_div_pow, Nat.pow_mul]; rfl

/-! ## The sum -/

noncomputable def gT (TZ : List (List (List (Option Nat)))) (d0 d1 E : Nat) : Option Nat := nth (nth (nth TZ [] d0) [] d1) none E
noncomputable def ov (o : Option Nat) : Nat := Option.rec 0 (fun v => v) o
noncomputable def os (o : Option Nat) : Bool := Option.rec false (fun _ => true) o

section
variable (BV : List (List Vt)) (TZ : List (List (List (Option Nat))))

noncomputable def bd (κ : Ky) (d0 d1 e : Nat) : Nat := Nat.mod (Nat.shiftRight (gB BV d0 d1 0 κ.q κ.r κ.n κ.d κ.l) (Nat.mul 32 e)) xb

/-- One term, left out if the first factor is 0. -/
noncomputable def ut (b : Nat) (o : Option Nat) : Nat := Nat.rec 0 (fun _ _ => Nat.mul b (ov o)) b
noncomputable def us (b : Nat) (o : Option Nat) : Bool := Nat.rec true (fun _ _ => os o) b

noncomputable def Uc (κ : Ky) : Nat :=
  Sr (List.range 16) fun D => Sr (List.range (Nat.succ D)) fun d0 => Sr (List.range (Nat.succ κ.M)) fun e =>
    ut (bd BV κ d0 (Nat.sub D d0) e) (gT TZ d0 (Nat.sub D d0) (mn κ.A (Nat.sub κ.C e)))

noncomputable def Us (κ : Ky) : Bool :=
  (List.range 16).all fun D => (List.range (Nat.succ D)).all fun d0 => (List.range (Nat.succ κ.M)).all fun e =>
    us (bd BV κ d0 (Nat.sub D d0) e) (gT TZ d0 (Nat.sub D d0) (mn κ.A (Nat.sub κ.C e)))

/-- Everything the kernel checks for a key. -/
noncomputable def okU (κ : Ky) (u : Nat) : Bool := and (Us BV TZ κ) (Nat.beq (Uc BV TZ κ) u)

def okb (κ : Ky) : Bool := Nat.ble κ.q 1 && (Nat.ble κ.r 2 && (Nat.ble κ.n 2 && (Nat.ble κ.d 1 && (Nat.ble κ.l 1 && (Nat.ble κ.M 8 && Nat.ble κ.M κ.C)))))

variable {BV TZ}

/-- What the entries of `TZ` are. -/
def TZok (tb : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat) (t : Nat) (TZ : List (List (List (Option Nat)))) : Prop :=
  ∀ d0 d1 E v, gT TZ d0 d1 E = some v → v = Vs (vT tb t d0 d1 E)

theorem Vs_mulc (c : Nat) (f : Nat → Nat) : c * Vs f = Vs fun p => c * f p := by
  unfold Vs; rw [← S_mul_left]; apply S_congr; intro p _; rw [Nat.mul_assoc]

theorem Vs_S {α : Type} (l : List α) (f : α → Nat → Nat) : S l (fun a => Vs (f a)) = Vs fun p => S l fun a => f a p := by
  unfold Vs; rw [S_comm]; apply S_congr; intro p _; rw [S_mul_right]

theorem Uc_ok {tb : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat} (hB : chkB BV = true) {κ : Ky} (hT : TZok tb κ.t TZ) (hκ : okb κ = true) {u : Nat}
    (h : okU BV TZ κ u = true) : u = Vs (vd (wt tb) [] κ) := by
  unfold okb at hκ
  simp only [Bool.and_eq_true] at hκ
  obtain ⟨h1, h2, h3, h4, h5, h6, _⟩ := hκ
  have h1 := Nat.le_of_ble_eq_true h1
  have h2 := Nat.le_of_ble_eq_true h2
  have h3 := Nat.le_of_ble_eq_true h3
  have h4 := Nat.le_of_ble_eq_true h4
  have h5 := Nat.le_of_ble_eq_true h5
  have h6 := Nat.le_of_ble_eq_true h6
  have h : (Us BV TZ κ && Nat.beq (Uc BV TZ κ) u) = true := h
  rw [Bool.and_eq_true] at h
  rw [← (beq_iff _ _).1 h.2]
  have e1 : Uc BV TZ κ = S (List.range 16) fun D => S (List.range (D + 1)) fun d0 => S (List.range (κ.M + 1)) fun e =>
      Vs fun p => bl κ.q κ.r κ.n κ.d κ.l d0 (D - d0) e * vT tb κ.t d0 (D - d0) (min κ.A (κ.C - e)) p := by
    unfold Uc
    simp only [Sr_eq]
    apply S_congr; intro D hD
    apply S_congr; intro d0 hd
    apply S_congr; intro e he
    have hu := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 h.1 D hD) d0 hd) e he
    rw [List.mem_range] at hD hd
    have hb : bd BV κ d0 (Nat.sub D d0) e = bl κ.q κ.r κ.n κ.d κ.l d0 (D - d0) e :=
      gB_ok hB (by show d0 + (D - d0) < 16; omega) h1 h2 h3 h4 h5 e
    rw [hb] at hu ⊢
    rw [mn_eq] at hu ⊢
    have hu : us (bl κ.q κ.r κ.n κ.d κ.l d0 (D - d0) e) (gT TZ d0 (D - d0) (min κ.A (κ.C - e))) = true := hu
    show ut (bl κ.q κ.r κ.n κ.d κ.l d0 (D - d0) e) (gT TZ d0 (D - d0) (min κ.A (κ.C - e))) = _
    have ho := hT d0 (D - d0) (min κ.A (κ.C - e))
    rw [← Vs_mulc]
    generalize bl κ.q κ.r κ.n κ.d κ.l d0 (D - d0) e = b at hu ⊢
    cases b with
    | zero => rw [Nat.zero_mul]; rfl
    | succ b =>
      cases hg : gT TZ d0 (D - d0) (min κ.A (κ.C - e)) with
      | none => rw [hg] at hu; cases hu
      | some v => show (b + 1) * v = _; rw [ho v hg]
  rw [e1]
  simp only [Vs_S]
  apply Vs_congr; intro p _
  unfold vd vT
  simp only [List.length_nil, Nat.zero_add, List.map_nil, List.nil_append, Nat.sub_zero]
  by_cases hp : (iv (p % 675)).s + p / 675 ≤ κ.t
  · simp only [hp, ite_true]
    rw [NG_base (wt tb) (κ := κ) ⟨h1, h2, h3, h4, h5⟩ h6 (by
      intro x hx
      unfold il fl at hx
      simp only [List.mem_append, List.mem_replicate] at hx
      rcases hx with ((⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩) | (⟨_, rfl⟩ | ⟨_, rfl⟩)) <;> rfl)]
  · simp only [hp, ite_false, Nat.mul_zero, S_zero]

end

end Chess.R5.T.Ex
