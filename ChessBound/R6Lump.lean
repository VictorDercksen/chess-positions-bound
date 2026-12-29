import ChessBound.R5Pawn
/-!
# Compression of the pawn states: the abstract statement

The value of a file depends on the values behind it only through ten sums over words (`tw`): all words of length 0 to 6, and
the words of length 1 and 2 with a white pawn at a given place. `ET` is the file as an additive, monotone function of these ten
values, `TT` the same for several files, as a function of the list of the types. The value function `VF` is `TT` applied to a
function `UU` that depends on the pawn state and not on the kings (`VF_le`). A machine with other functions (`CC`) is evaluated
by the same recursion (`HC_eq`). So an inequality between `UU` and `CC` for all lists of types carries over to the values of all
pairs of kings (`TT_mono`).
-/

namespace Chess.R6
open Count R5

/-! ## Types of the contents of a file -/

/-- The words of a type: 0 to 6 = that many pawns, 7 = one white pawn, 8 = two pawns, the lower one white, 9 = two pawns, the
upper one white. -/
def tw (τ : Nat) : List (List Bool) :=
  if τ < 7 then Wd τ else if τ = 7 then Wx 0 0 else if τ = 8 then Wx 0 1 else Wx 1 0

/-- Type that stands for the words with a white pawn after `j` and before `t` letters. For three or more pawns the place of the
white pawn is ignored. -/
def xt (j t : Nat) : Nat := if j + t = 0 then 7 else if j + t = 1 then 8 + j else j + t + 1

theorem Wx_le (j t : Nat) (f : List Bool → Nat) : S (Wx j t) f ≤ S (Wd (j + t + 1)) f := by
  induction t generalizing f with
  | zero =>
    simp only [Wx, S_map, Nat.add_zero]
    rw [Wd_ext j f]
    exact S_mono fun _ _ => Nat.le_add_right _ _
  | succ t ih =>
    have h1 := (Wx_ext j).1 t f
    rw [h1, show j + (t + 1) + 1 = (j + t + 1) + 1 by omega, Wd_ext (j + t + 1) f]
    exact ih _

theorem Wx_xt (j t : Nat) (h : j + t ≤ 5) (f : List Bool → Nat) : S (Wx j t) f ≤ S (tw (xt j t)) f := by
  unfold xt
  by_cases h0 : j + t = 0
  · obtain ⟨rfl, rfl⟩ : j = 0 ∧ t = 0 := by omega
    exact Nat.le_refl _
  · by_cases h1 : j + t = 1
    · rcases (by omega : (j = 0 ∧ t = 1) ∨ (j = 1 ∧ t = 0)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact Nat.le_refl _
    · rw [ite_eq_right h0, ite_eq_right h1]
      unfold tw
      rw [ite_eq_left (by omega)]
      exact Wx_le j t f

/-! ## The file as a function of ten values -/

/-- `gF` with functions instead of lists. -/
def gN : List Cell → (Nat → Nat → Nat) → (Nat → Nat → Nat → Nat) → Nat → Nat
  | [], N, _ => N 0
  | c :: cs, N, X => dOp c (gN cs N X) (gN cs (fun t => N (t + 1)) fun j => X (j + 1)) (gN cs (X 0) fun _ _ _ => 0)

theorem gF_eq (cs : List Cell) (F : List (Nat → Nat)) (Y : List (List (Nat → Nat))) :
    gF cs F Y = gN cs (fun t => F.getD t fun _ => 0) fun j t => (Y.getD j []).getD t fun _ => 0 := by
  induction cs generalizing F Y with
  | nil => simp only [gF, gN, headD_eq]
  | cons c cs ih =>
    funext i
    simp only [gF, gN, ih, tail_getD, headD_eq]
    rfl

theorem gN_mono (cs : List Cell) {N N' : Nat → Nat → Nat} {X X' : Nat → Nat → Nat → Nat} (hN : ∀ t i, N t i ≤ N' t i)
    (hX : ∀ j t i, X j t i ≤ X' j t i) (i : Nat) : gN cs N X i ≤ gN cs N' X' i := by
  induction cs generalizing N N' X X' i with
  | nil => exact hN 0 i
  | cons c cs ih =>
    exact dOp_mono c (ih hN hX) (fun _ => ih (fun t => hN (t + 1)) fun j => hX (j + 1))
      (fun _ => ih (hX 0) fun _ _ _ => Nat.le_refl _) i

theorem S_gN {α : Type} (l : List α) (cs : List Cell) (N : α → Nat → Nat → Nat) (X : α → Nat → Nat → Nat → Nat) (i : Nat) :
    S l (fun a => gN cs (N a) (X a) i) =
      gN cs (fun t j => S l fun a => N a t j) (fun j t k => S l fun a => X a j t k) i := by
  induction cs generalizing N X i with
  | nil => rfl
  | cons c cs ih =>
    simp only [gN]
    rw [S_dOp]
    congr 1
    · funext j; exact ih _ _ j
    · funext j; exact ih _ _ j
    · funext j
      rw [ih]
      congr 1
      funext _ _ _; exact S_zero l

/-- Value of a file, as a function of the values of the ten types. The types 7 to 9 occur only if the file has a cell where a
black pawn is not allowed. -/
def ET (f : Bool × List Cell) (Ψ : Nat → Nat → Nat) (i : Nat) : Nat :=
  if f.1 then dOut (gN f.2 (fun t => dIn fun j => if t < 7 then Ψ t j else 0) fun _ _ _ => 0) i
  else gN f.2 (fun t j => if t < 7 then Ψ t j else 0)
    (fun j t k => if plain f.2 = false ∧ j + t ≤ 5 then Ψ (xt j t) k else 0) i

/-- The types that occur in a file. -/
def okT (f : Bool × List Cell) (τ : Nat) : Prop := τ < 7 ∨ (plain f.2 = false ∧ τ < 10)

theorem xt_lt {j t : Nat} (h : j + t ≤ 5) : xt j t < 10 := by
  unfold xt; split
  · omega
  · split <;> omega

theorem ET_mono (f : Bool × List Cell) {Ψ Ψ' : Nat → Nat → Nat} (h : ∀ τ, okT f τ → ∀ i, Ψ τ i ≤ Ψ' τ i) (i : Nat) :
    ET f Ψ i ≤ ET f Ψ' i := by
  have h7 : ∀ t j, (if t < 7 then Ψ t j else 0) ≤ if t < 7 then Ψ' t j else 0 := by
    intro t j; split
    · exact h t (.inl (by assumption)) j
    · exact Nat.le_refl _
  unfold ET; split
  · exact dOut_mono (gN_mono _ (fun t => dIn_mono (h7 t)) fun _ _ _ => Nat.le_refl _) i
  · refine gN_mono _ h7 (fun j t k => ?_) i
    split
    · rename_i h1; exact h _ (.inr ⟨h1.1, xt_lt h1.2⟩) k
    · exact Nat.le_refl _

theorem S_dOut' {α : Type} (l : List α) (A : α → Nat → Nat) (i : Nat) :
    S l (fun a => dOut (A a) i) = dOut (fun j => S l fun a => A a j) i := by
  unfold dOut; split
  · exact S_add _ _ _
  · exact S_zero l

theorem S_ite {α : Type} (l : List α) (p : Prop) [Decidable p] (g : α → Nat) :
    S l (fun a => if p then g a else 0) = if p then S l g else 0 := by
  split
  · rfl
  · exact S_zero l

theorem S_ET {α : Type} (l : List α) (f : Bool × List Cell) (Ψ : α → Nat → Nat → Nat) (i : Nat) :
    S l (fun a => ET f (Ψ a) i) = ET f (fun τ j => S l fun a => Ψ a τ j) i := by
  unfold ET
  split
  · rw [S_dOut']
    congr 1; funext j
    rw [S_gN]
    congr 1
    · funext t j; rw [S_dIn]; congr 1; funext k; exact S_ite _ _ _
    · funext _ _ _; exact S_zero l
  · rw [S_gN]
    congr 1
    · funext t j; exact S_ite _ _ _
    · funext j t k; exact S_ite _ _ _

theorem ET_smul (e : Nat) (f : Bool × List Cell) (Ψ : Nat → Nat → Nat) (i : Nat) :
    ET f (fun τ j => e * Ψ τ j) i = e * ET f Ψ i := by
  have := S_ET (List.replicate e ()) f (fun _ => Ψ) i
  simp only [S_replicate] at this
  exact this.symm

theorem range_getF {n t : Nat} (g : Nat → Nat → Nat) (i : Nat) :
    (((List.range n).map g).getD t fun _ => 0) i = if t < n then g t i else 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : t < n
  · rw [List.getElem?_range h, ite_eq_left h]; rfl
  · rw [List.getElem?_eq_none (by simpa using h), ite_eq_right h]; rfl

/-- A file of the present evaluation is bounded by `ET`. -/
theorem file_le {kg : Bool} {cs : List Cell} {J u : Nat} (hJ : J + u ≤ 5) (hc : fileOK kg cs J u = true)
    (Φ : List Bool → Nat → Nat) (i : Nat) :
    fileVal kg cs Φ i ≤ ET (kg, cs) (fun τ j => S (tw τ) fun w => Φ w j) i := by
  simp only [fileOK, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hc
  obtain ⟨⟨_, hc2⟩, hc3⟩ := hc
  have h7 : ∀ t < 7, tw t = Wd t := fun t ht => by unfold tw; exact ite_eq_left ht
  cases kg with
  | true =>
    have hpl : plain cs = true := by simpa using hc3
    simp only [fileVal, ET, ite_true]
    refine dOut_mono (fun j => ?_) i
    have hn : cs.countP pawnCell ≤ 6 := by
      have : ∀ (l : List Cell) (J n : Nat), plain l = true → fits u l J n = true → l.countP pawnCell ≤ n := by
        intro l
        induction l with
        | nil => intro _ _ _ _; exact Nat.zero_le _
        | cons c l ih =>
          intro J n hp hf
          unfold plain at hp
          rw [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hp
          simp only [fits, hp.1, Bool.false_eq_true, ite_false] at hf
          rw [List.countP_cons]
          by_cases hb : usesB c = true
          · rw [ite_eq_left hb] at hf
            simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hf
            have : (if pawnCell c = true then 1 else 0) ≤ 1 := by split <;> omega
            rcases hf.2 with h | h
            · omega
            · have := ih _ _ hp.2 h.2; omega
          · rw [ite_eq_right hb] at hf
            have h1 : pawnCell c = false := by simp [pawnCell, hp.1, hb]
            rw [h1]; exact ih _ _ hp.2 hf
      exact this cs J 6 hpl hc2
    have h := vc_le_plain (fun w => dIn (Φ w)) cs hpl Wd Wd_ext
      ((List.range 7).map fun t => dIn fun j => S (Wd t) fun w => Φ w j) [] 6 hn (fun t ht k => by
        rw [range_getF, ite_eq_left (by omega), S_dIn]; exact Nat.le_refl _) j
    rw [gF_eq] at h
    simp only [Wd, S_cons, S_nil, Nat.add_zero] at h
    refine Nat.le_trans h (gN_mono _ (fun t k => ?_) (fun a b k => ?_) j)
    · rw [range_getF]; split
      · rename_i h1; rw [h7 t h1]; exact Nat.le_refl _
      · exact Nat.zero_le _
    · simp
  | false =>
    simp only [fileVal, ET, Bool.false_eq_true, ite_false]
    have hF : Up Φ Wd ((List.range 7).map fun t j => S (Wd t) fun w => Φ w j) 6 := fun t ht k => by
      rw [range_getF, ite_eq_left (by omega)]; exact Nat.le_refl _
    have hYg : ∀ j t k, ((((List.range (J + 1)).map fun j => (List.range (u + 1)).map fun t k => S (Wx j t) fun w =>
        Φ w k).getD j []).getD t fun _ => 0) k = if j ≤ J ∧ t ≤ u then S (Wx j t) (fun w => Φ w k) else 0 := by
      intro j t k
      by_cases hj : j < J + 1
      · rw [List.getD_eq_getElem?_getD (l := (List.range (J + 1)).map _), List.getElem?_map, List.getElem?_range hj]
        show (((List.range (u + 1)).map _).getD t fun _ => 0) k = _
        rw [range_getF]
        by_cases ht : t < u + 1
        · rw [ite_eq_left ht, ite_eq_left (by omega)]
        · rw [ite_eq_right ht, ite_eq_right (by omega)]
      · rw [getD_ge ((List.range (J + 1)).map _) j [] (by simp only [List.length_map, List.length_range]; omega),
          ite_eq_right (by omega)]; rfl
    cases hp : plain cs with
    | true =>
      have h := vc_le Φ cs u J 6 hc2 Wd Wd_ext Wx Wx_ext _ [] hF (.inl hp) i
      rw [gF_eq] at h
      simp only [Wd, S_cons, S_nil, Nat.add_zero] at h
      refine Nat.le_trans h (gN_mono _ (fun t k => ?_) (fun a b k => by simp) i)
      rw [range_getF]; split
      · rename_i h1; rw [h7 t h1]; exact Nat.le_refl _
      · exact Nat.zero_le _
    | false =>
      have h := vc_le Φ cs u J 6 hc2 Wd Wd_ext Wx Wx_ext _ ((List.range (J + 1)).map fun j => (List.range (u + 1)).map
        fun t k => S (Wx j t) fun w => Φ w k) hF (.inr fun j hj t ht k => by
          rw [hYg, ite_eq_left ⟨hj, ht⟩]; exact Nat.le_refl _) i
      rw [gF_eq] at h
      simp only [Wd, S_cons, S_nil, Nat.add_zero] at h
      refine Nat.le_trans h (gN_mono _ (fun t k => ?_) (fun a b k => ?_) i)
      · rw [range_getF]; split
        · rename_i h1; rw [h7 t h1]; exact Nat.le_refl _
        · exact Nat.zero_le _
      · rw [hYg]; split
        · rename_i h1
          rw [ite_eq_left ⟨rfl, by omega⟩]
          exact Wx_xt a b (by omega) _
        · exact Nat.zero_le _

/-! ## Several files -/

/-- The last `k` files applied to a function of the list of types and the digit. -/
def TT (fl : Nat → Bool × List Cell) : Nat → (List Nat → Nat → Nat) → Nat → Nat
  | 0, g, i => g [] i
  | k + 1, g, i => ET (fl (7 - k)) (fun τ => TT fl k fun κ => g (τ :: κ)) i

/-- Lists of types that can occur in the last `k` files. -/
def Adm (fl : Nat → Bool × List Cell) : Nat → List Nat → Prop
  | 0, κ => κ = []
  | _ + 1, [] => False
  | k + 1, τ :: κ => okT (fl (7 - k)) τ ∧ Adm fl k κ

theorem TT_mono (fl : Nat → Bool × List Cell) (k : Nat) {g g' : List Nat → Nat → Nat}
    (h : ∀ κ, Adm fl k κ → ∀ i, g κ i ≤ g' κ i) (i : Nat) : TT fl k g i ≤ TT fl k g' i := by
  induction k generalizing g g' i with
  | zero => exact h [] rfl i
  | succ k ih => exact ET_mono _ (fun τ hτ => ih fun κ hκ => h (τ :: κ) ⟨hτ, hκ⟩) i

theorem S_TT {α : Type} (l : List α) (fl : Nat → Bool × List Cell) (k : Nat) (g : α → List Nat → Nat → Nat) (i : Nat) :
    S l (fun a => TT fl k (g a) i) = TT fl k (fun κ j => S l fun a => g a κ j) i := by
  induction k generalizing g i with
  | zero => rfl
  | succ k ih =>
    simp only [TT]
    rw [S_ET]
    congr 1
    funext τ j; exact ih _ j

theorem TT_smul (e : Nat) (fl : Nat → Bool × List Cell) (k : Nat) (g : List Nat → Nat → Nat) (i : Nat) :
    TT fl k (fun κ j => e * g κ j) i = e * TT fl k g i := by
  have := S_TT (List.replicate e ()) fl k (fun _ => g) i
  simp only [S_replicate] at this
  exact this.symm

/-- Value of a pawn state for the last `k` files with the types `κ`. It does not depend on the kings. -/
def UU (H : PS → Nat → Nat) : Nat → PS → List Nat → Nat → Nat
  | 0, π, _, i => H π i
  | k + 1, π, κ, i => S (tw (κ.headD 0)) fun w => UU H k (act (7 - k) π w) κ.tail i

/-- The conditions on the files. -/
def FlOK (fl : Nat → Bool × List Cell) : Prop := ∀ d < 8, ∃ J u, J + u ≤ 5 ∧ fileOK (fl d).1 (fl d).2 J u = true

theorem VF_le (H : PS → Nat → Nat) {fl : Nat → Bool × List Cell} (hf : FlOK fl) (k : Nat) (π : PS) (i : Nat) :
    VF H fl k π i ≤ TT fl k (UU H k π) i := by
  induction k generalizing π i with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    obtain ⟨J, u, h1, h2⟩ := hf (7 - k) (by omega)
    simp only [VF, TT]
    refine Nat.le_trans (file_le h1 h2 _ i) (ET_mono _ (fun τ _ j => ?_) i)
    refine Nat.le_trans (S_mono fun w _ => ih _ j) ?_
    rw [S_TT]
    exact Nat.le_refl _

/-! ## The compressed machine -/

/-- The machine: `B d t τ` lists the coefficients and functions behind file `d` for function `t` and type `τ`. -/
abbrev Mch := Nat → Nat → Nat → List (Nat × Nat)

/-- Function `t` of the machine for the last `k` files. -/
def CC (B : Mch) (top : Nat → Nat → Nat) : Nat → Nat → List Nat → Nat → Nat
  | 0, t, _, i => top t i
  | k + 1, t, κ, i => S (B (7 - k) t (κ.headD 0)) fun z => z.1 * CC B top k z.2 κ.tail i

/-- Its value for a pair of kings, by the recursion that is evaluated. -/
def HC (B : Mch) (top : Nat → Nat → Nat) (fl : Nat → Bool × List Cell) : Nat → Nat → Nat → Nat
  | 0, t, i => top t i
  | k + 1, t, i => ET (fl (7 - k)) (fun τ => smG (HC B top fl k) (B (7 - k) t τ)) i

theorem HC_eq (B : Mch) (top : Nat → Nat → Nat) (fl : Nat → Bool × List Cell) (k t i : Nat) :
    HC B top fl k t i = TT fl k (CC B top k t) i := by
  induction k generalizing t i with
  | zero => rfl
  | succ k ih =>
    simp only [HC, TT]
    congr 1
    funext τ j
    unfold smG
    have : ∀ z : Nat × Nat, z.1 * HC B top fl k z.2 j = TT fl k (fun κ m => z.1 * CC B top k z.2 κ m) j := by
      intro z; rw [ih, TT_smul]
    simp only [this]
    rw [S_TT]
    rfl

/-- The value of a pair of kings from an inequality for all lists of types. -/
theorem VF_le_HC {H : PS → Nat → Nat} {B : Mch} {top : Nat → Nat → Nat} {fl : Nat → Bool × List Cell} (hf : FlOK fl)
    {k t E E' : Nat} {π : PS} (h : ∀ κ, Adm fl k κ → ∀ i, E * UU H k π κ i ≤ E' * CC B top k t κ i) (i : Nat) :
    E * VF H fl k π i ≤ E' * HC B top fl k t i := by
  refine Nat.le_trans (Nat.mul_le_mul_left E (VF_le H hf k π i)) ?_
  rw [HC_eq, ← TT_smul, ← TT_smul]
  exact TT_mono fl k h i

end Chess.R6
