import ChessBound.R7Path
/-!
# Files with a forced pawn, also on the file of `M`'s king

As in `R7Lump` (same names, namespace `Chess.R7.Ep`), but `ET7` uses the types with a fixed pawn also on the file of `M`'s king.
-/

namespace Chess.R7.Ep
open Count R5 R6

/-- Conditions on a file: at most 6 cells for pawns, at most one for a white pawn only. -/
def okF (f : Fr) : Bool :=
  Nat.ble (f.cs.countP Cl.pw) 6 && one7 f.cs

/-- Value of a file, as a function of the values of the ten types. -/
def ET7 (f : Fr) (Ψ : Nat → Fn) (j i : Nat) : Nat :=
  S (f.inn.getD j []) fun s =>
    if f.kg then dOut (gG f.cs (fun t s => dIn (f.o (fun j i => if t < 7 then Ψ t j i else 0) s))
      (fun k t s => dIn (f.o (fun j i => if f.cs.any Cl.sp = true ∧ k + t ≤ 5 then Ψ (xt k t) j i else 0) s)) s) i
    else gG f.cs (fun t => f.o fun j i => if t < 7 then Ψ t j i else 0)
      (fun k t => f.o fun j i => if f.cs.any Cl.sp = true ∧ k + t ≤ 5 then Ψ (xt k t) j i else 0) s i

/-- Some cell for pawns stands below a cell with a white pawn only. -/
def lowB : List Cl → Bool
  | [] => false
  | c :: cs => (c.pw && cs.any Cl.sp) || lowB cs

/-- `gG_mono`; pawns below the fixed one are possible only if there are cells for them. -/
theorem gG_monoL (cs : List Cl) (n : Nat) (hn : cs.countP Cl.pw ≤ n) {N N' : Nat → Fn} {X X' : Nat → Nat → Fn}
    (hN : ∀ t ≤ n, ∀ j i, N t j i ≤ N' t j i) (hX : cs.any Cl.sp = true → ∀ k t, k + t + 1 ≤ n → (k = 0 ∨ lowB cs = true) → ∀ j i, X k t j i ≤ X' k t j i)
    (j i : Nat) : gG cs N X j i ≤ gG cs N' X' j i := by
  induction cs generalizing n N N' X X' j i with
  | nil => exact hN 0 (Nat.zero_le _) j i
  | cons c cs ih =>
    rw [List.countP_cons] at hn
    rw [List.any_cons] at hX
    simp only [gG]
    have hsp : c.sp = true → c.pw = true := by
      intro h
      obtain ⟨l, h1, h2⟩ := List.any_eq_true.1 h
      obtain ⟨tm, h3, h4⟩ := List.any_eq_true.1 h2
      exact List.any_eq_true.2 ⟨l, h1, List.any_eq_true.2 ⟨tm, h3, by cases tm <;> first | rfl | cases h4⟩⟩
    refine dCl_mono c (ih n (by omega) hN fun h k t ht h1 => hX (by rw [h]; exact Bool.or_true _) k t ht (h1.imp id fun h2 => by
      show ((c.pw && cs.any Cl.sp) || lowB cs) = true; rw [h2]; exact Bool.or_true _)) (fun hp => ?_) (fun hs => ?_) j i
    · rw [hp] at hn
      simp only [ite_true] at hn
      exact ih (n - 1) (by omega) (fun t ht => hN (t + 1) (by omega)) fun h k t ht _ => hX (by rw [h]; exact Bool.or_true _) (k + 1) t (by omega)
        (.inr (by show ((c.pw && cs.any Cl.sp) || lowB cs) = true; rw [hp, h]; rfl))
    · rw [hsp hs] at hn
      simp only [ite_true] at hn
      exact ih (n - 1) (by omega) (fun t ht => hX (by rw [hs]; rfl) 0 t (by omega) (.inl rfl)) fun _ _ _ _ _ _ _ => Nat.le_refl _

/-- The types that occur in a file. -/
def okT7 (f : Fr) (τ : Nat) : Prop := τ < 7 ∨ (f.cs.any Cl.sp = true ∧ τ < 10 ∧ (τ = 9 → lowB f.cs = true))

theorem ET7_mono (f : Fr) {Ψ Ψ' : Nat → Fn} (h : ∀ τ, okT7 f τ → ∀ j, f.st j → ∀ i, Ψ τ j i ≤ Ψ' τ j i) (j i : Nat) :
    ET7 f Ψ j i ≤ ET7 f Ψ' j i := by
  have h7 : ∀ t s i, f.o (fun j i => if t < 7 then Ψ t j i else 0) s i ≤ f.o (fun j i => if t < 7 then Ψ' t j i else 0) s i := by
    intro t s i
    refine f.o_mono (fun s j hs i => ?_) s i
    split
    · exact h t (.inl (by assumption)) j ⟨s, hs⟩ i
    · exact Nat.le_refl _
  have h8 : ∀ k t, (k = 0 ∨ lowB f.cs = true) → ∀ s i, f.o (fun j i => if f.cs.any Cl.sp = true ∧ k + t ≤ 5 then Ψ (xt k t) j i else 0) s i ≤
      f.o (fun j i => if f.cs.any Cl.sp = true ∧ k + t ≤ 5 then Ψ' (xt k t) j i else 0) s i := by
    intro k t hk s i
    refine f.o_mono (fun s j hs i => ?_) s i
    split
    · rename_i h1
      exact h _ (.inr ⟨h1.1, xt_lt h1.2, fun h9 => hk.resolve_left fun h0 => by
        subst h0; revert h9; unfold xt; repeat' split
        all_goals omega⟩) j ⟨s, hs⟩ i
    · exact Nat.le_refl _
  refine S_mono fun s _ => ?_
  split
  · exact dOut_mono (fun i => gG_monoL _ _ (Nat.le_refl _) (fun t _ j => dIn_mono (h7 t j)) (fun _ k t _ hk j => dIn_mono (h8 k t hk j)) s i) i
  · exact gG_monoL _ _ (Nat.le_refl _) (fun t _ => h7 t) (fun _ k t _ hk => h8 k t hk) s i

theorem S_ET7 {α : Type} (l : List α) (f : Fr) (Ψ : α → Nat → Fn) (j i : Nat) :
    S l (fun a => ET7 f (Ψ a) j i) = ET7 f (fun τ j i => S l fun a => Ψ a τ j i) j i := by
  unfold ET7
  rw [S_comm]
  apply S_congr; intro s _
  have e : ∀ (p : Prop) [Decidable p] (τ : Nat) (s i : Nat), S l (fun a => f.o (fun j i => if p then Ψ a τ j i else 0) s i) =
      f.o (fun j i => if p then S l (fun a => Ψ a τ j i) else 0) s i := by
    intro p _ τ s i
    rw [Fr.S_o]
    congr 1; funext j i; exact S_ite _ _ _
  split
  · rw [S_dOut']
    congr 1; funext i
    rw [S_gG]
    congr 1
    · funext t s i; rw [S_dIn]; congr 1; funext k; exact e _ _ _ _
    · funext k t s i; rw [S_dIn]; congr 1; funext m; exact e _ _ _ _
  · rw [S_gG]
    congr 1
    · funext t s i; exact e _ _ _ _
    · funext k t s i; exact e _ _ _ _

theorem ET7_smul (e : Nat) (f : Fr) (Ψ : Nat → Fn) (j i : Nat) : ET7 f (fun τ j i => e * Ψ τ j i) j i = e * ET7 f Ψ j i := by
  have := S_ET7 (List.replicate e ()) f (fun _ => Ψ) j i
  simp only [S_replicate] at this
  exact this.symm

/-- The combinations can be made before the file. -/
theorem ET7_mix (f : Fr) (Ψ : Nat → Fn) (j i : Nat) : ET7 f Ψ j i = ET7 { f with mx := [] } (fun τ => mixF f.mx (Ψ τ)) j i := by
  have e : ∀ (p : Prop) [Decidable p] (τ : Nat), f.o (fun j i => if p then Ψ τ j i else 0) =
      ({ f with mx := [] } : Fr).o (fun j i => if p then mixF f.mx (Ψ τ) j i else 0) := by
    intro p _ τ
    funext s i
    unfold Fr.o
    show (match f.out.getD s none with | some j => _ | none => 0) = match f.out.getD s none with | some j => _ | none => 0
    cases f.out.getD s none with
    | none => rfl
    | some j =>
      show mixF f.mx _ j i = if p then mixF f.mx (Ψ τ) j i else 0
      by_cases hp : p
      · simp only [hp, ite_true]
      · simp only [hp, ite_false]
        cases f.mx with
        | nil => rfl
        | cons a mx => exact S_eq_zero fun y _ => Nat.mul_zero _
  unfold ET7
  simp only [e]

theorem file7_le {f : Fr} (hc : okF f = true) (Φ : List Bool → Fn) (j i : Nat) :
    fv7 f Φ j i ≤ ET7 f (fun τ j i => S (tw τ) fun w => Φ w j i) j i := by
  simp only [okF, Bool.and_eq_true] at hc
  obtain ⟨h1, h2⟩ := hc
  have h1 := Nat.le_of_ble_eq_true h1
  have h7 : ∀ t < 7, tw t = Wd t := fun t ht => by unfold tw; exact ite_eq_left ht
  have n1 : ∀ t ≤ 6, ∀ s i, f.o (fun j i => S (Wd t) fun w => Φ w j i) s i ≤
      f.o (fun j i => if t < 7 then S (tw t) (fun w => Φ w j i) else 0) s i := fun t ht s i => f.o_mono (fun s j _ i => by
    rw [ite_eq_left (by omega), h7 t (by omega)]; exact Nat.le_refl _) s i
  have n2 : f.cs.any Cl.sp = true → ∀ k t, k + t + 1 ≤ 6 → ∀ s i, f.o (fun j i => S (Wx k t) fun w => Φ w j i) s i ≤
      f.o (fun j i => if f.cs.any Cl.sp = true ∧ k + t ≤ 5 then S (tw (xt k t)) (fun w => Φ w j i) else 0) s i := fun hs k t ht s i =>
    f.o_mono (fun s j _ i => by rw [ite_eq_left ⟨hs, by omega⟩]; exact Wx_xt k t (by omega) _) s i
  refine S_mono fun s _ => ?_
  split
  · refine dOut_mono (fun i => ?_) i
    have := vc7_le (fun w s => dIn (f.o (Φ w) s)) f.cs Wd Wd_ext (fun t s => dIn (f.o (fun j i => S (Wd t) fun w => Φ w j i) s))
      (fun k t s => dIn (f.o (fun j i => S (Wx k t) fun w => Φ w j i) s)) (fun t s i => by
        rw [S_dIn]; refine dIn_mono (fun i => ?_) i
        rw [Fr.S_o]; exact Nat.le_refl _) (.inr ⟨h2, fun k t R hR h0 s i => by
        rw [Wx_unique hR h0 rfl t, S_dIn]; refine dIn_mono (fun i => ?_) i
        rw [Fr.S_o]; exact Nat.le_refl _⟩) s i
    simp only [Wd, S_cons, S_nil, Nat.add_zero] at this
    exact Nat.le_trans this (gG_mono _ 6 h1 (fun t ht s i => dIn_mono (n1 t ht s) i) (fun hs k t ht s i => dIn_mono (n2 hs k t ht s) i) s i)
  · have := vc7_le (fun w => f.o (Φ w)) f.cs Wd Wd_ext (fun t => f.o fun j i => S (Wd t) fun w => Φ w j i)
      (fun k t => f.o fun j i => S (Wx k t) fun w => Φ w j i) (fun t s i => by rw [Fr.S_o]; exact Nat.le_refl _)
      (.inr ⟨h2, fun k t R hR h0 s i => by
        rw [Wx_unique hR h0 rfl t, Fr.S_o]; exact Nat.le_refl _⟩) s i
    simp only [Wd, S_cons, S_nil, Nat.add_zero] at this
    exact Nat.le_trans this (gG_mono _ 6 h1 n1 n2 s i)

/-! ## Several files -/

def TT7 (fl : Nat → Fr) : Nat → (List Nat → Nat → Nat) → Fn
  | 0, g => fun _ i => g [] i
  | k + 1, g => ET7 (fl (7 - k)) fun τ => TT7 fl k fun κ => g (τ :: κ)

def Adm7 (fl : Nat → Fr) : Nat → List Nat → Prop
  | 0, κ => κ = []
  | _ + 1, [] => False
  | k + 1, τ :: κ => okT7 (fl (7 - k)) τ ∧ Adm7 fl k κ

theorem TT7_mono (fl : Nat → Fr) (k : Nat) {g g' : List Nat → Nat → Nat} (h : ∀ κ, Adm7 fl k κ → ∀ i, g κ i ≤ g' κ i)
    (j i : Nat) : TT7 fl k g j i ≤ TT7 fl k g' j i := by
  induction k generalizing g g' j i with
  | zero => exact h [] rfl i
  | succ k ih => exact ET7_mono _ (fun τ hτ j _ => ih (fun κ hκ => h (τ :: κ) ⟨hτ, hκ⟩) j) j i

theorem S_TT7 {α : Type} (l : List α) (fl : Nat → Fr) (k : Nat) (g : α → List Nat → Nat → Nat) (j i : Nat) :
    S l (fun a => TT7 fl k (g a) j i) = TT7 fl k (fun κ i => S l fun a => g a κ i) j i := by
  induction k generalizing g j i with
  | zero => rfl
  | succ k ih =>
    simp only [TT7]
    rw [S_ET7]
    congr 1
    funext τ j i; exact ih _ j i

theorem TT7_smul (e : Nat) (fl : Nat → Fr) (k : Nat) (g : List Nat → Nat → Nat) (j i : Nat) :
    TT7 fl k (fun κ i => e * g κ i) j i = e * TT7 fl k g j i := by
  have := S_TT7 (List.replicate e ()) fl k (fun _ => g) j i
  simp only [S_replicate] at this
  exact this.symm

def FlOK7 (fl : Nat → Fr) : Prop := ∀ d < 8, okF (fl d) = true

/-- Value of function `t` of the machine. -/
def HC7 (B : Mch) (top : Nat → Nat → Nat) (fl : Nat → Fr) : Nat → Nat → Fn
  | 0, t => fun _ i => top t i
  | k + 1, t => ET7 (fl (7 - k)) fun τ j i => S (B (7 - k) t τ) fun z => z.1 * HC7 B top fl k z.2 j i

theorem HC7_eq (B : Mch) (top : Nat → Nat → Nat) (fl : Nat → Fr) (k t j i : Nat) :
    HC7 B top fl k t j i = TT7 fl k (CC B top k t) j i := by
  induction k generalizing t j i with
  | zero => rfl
  | succ k ih =>
    simp only [HC7, TT7]
    congr 1
    funext τ j i
    have : ∀ z : Nat × Nat, z.1 * HC7 B top fl k z.2 j i = TT7 fl k (fun κ m => z.1 * CC B top k z.2 κ m) j i := by
      intro z; rw [ih, TT7_smul]
    simp only [this]
    rw [S_TT7]
    rfl

/-- The value depends only on the files still to come. -/
theorem HC7_congr (B : Mch) (top : Nat → Nat → Nat) (fl fl' : Nat → Fr) (k : Nat)
    (h : ∀ d < k, fl (7 - d) = fl' (7 - d)) : HC7 B top fl k = HC7 B top fl' k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext t
    simp only [HC7]
    rw [h k (by omega), ih fun d hd => h d (by omega)]

end Chess.R7.Ep
