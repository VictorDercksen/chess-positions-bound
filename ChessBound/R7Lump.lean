import ChessBound.R6Rel
import ChessBound.R5Shape
/-!
# Files with states of the lines of `D`'s king

A cell is a list of terms for every state `j`: one term for each kind of contents, with its factor and the next state. The digits
(number of officers, lines of `M`'s king) are those of `R5`: every term acts on them as a `Cell` of `R5` with one kind of contents. The
state `j` is separate; the values for the different `j` are different numbers in the evaluation.
-/

namespace Chess.R7
open Count R5 R6

/-! ## Terms -/

/-- Position of a cell at `M`'s king: on no line, on line `t` to the right or above, on line `t` to the left or below. -/
inductive Km | fr | rr (t : Nat) | ll (t : Nat)
  deriving DecidableEq, Repr

/-- Contents with factor and next state: empty; officer (weights times 8 for a closed and an open line of `M`'s king); a pawn; a white
pawn; the other king; `M`'s king. -/
inductive Tm
  | em (e j : Nat) | of (o w j : Nat) | pn (e j : Nat) | wp (e j : Nat) | kd (j : Nat) | km (j : Nat)
  deriving DecidableEq, Repr

def cO (p : Km) (o w : Nat) : Cell := match p with | .fr => .fr 0 o false | .rr t => .rr t 0 o w false | .ll t => .ll t 0 o w false
def cP (p : Km) (e : Nat) : Cell := match p with | .fr => .fr e 0 true | .rr t => .rr t e 0 0 true | .ll t => .ll t e 0 0 true
def cK (p : Km) : Cell := match p with | .fr => .dk | .rr t => .dr t | .ll t => .dl t

/-- Next state. -/
def Tm.j : Tm → Nat | .em _ j => j | .of _ _ j => j | .pn _ j => j | .wp _ j => j | .kd j => j | .km j => j

/-- The cell of `R5` for a term. -/
def Tm.c (p : Km) : Tm → Cell
  | .em e _ => .fr e 0 false | .of o w _ => cO p o w | .pn e _ => cP p e | .wp e _ => cP p e | .kd _ => cK p | .km _ => .mk

def Tm.pw : Tm → Bool | .pn .. => true | .wp .. => true | _ => false
def Tm.sp : Tm → Bool | .wp .. => true | _ => false

/-- Value of a term: `A` with the same number of pawns below, `B` with one more pawn, `X` with a white pawn here. -/
def Tm.val (p : Km) (tm : Tm) (A B X : Nat → Nat) (i : Nat) : Nat :=
  if tm.pw then dOp (tm.c p) (fun _ => 0) (if tm.sp then X else B) (fun _ => 0) i
  else dOp (tm.c p) A (fun _ => 0) (fun _ => 0) i

/-- A cell: position at `M`'s king, terms for each state. -/
structure Cl where
  p : Km
  t : List (List Tm)
  deriving DecidableEq, Repr

def Cl.tm (c : Cl) (j : Nat) : List Tm := c.t.getD j []
def Cl.pw (c : Cl) : Bool := c.t.any fun l => l.any Tm.pw
def Cl.sp (c : Cl) : Bool := c.t.any fun l => l.any Tm.sp

/-- Functions of state and digit. -/
abbrev Fn := Nat → Nat → Nat

def dCl (c : Cl) (A B X : Fn) (j i : Nat) : Nat := S (c.tm j) fun tm => tm.val c.p (A tm.j) (B tm.j) (X tm.j) i

theorem Tm.val_mono (p : Km) (tm : Tm) {A B X A' B' X' : Nat → Nat} (hA : ∀ i, A i ≤ A' i)
    (hB : tm.pw = true → ∀ i, B i ≤ B' i) (hX : tm.sp = true → ∀ i, X i ≤ X' i) (i : Nat) :
    tm.val p A B X i ≤ tm.val p A' B' X' i := by
  unfold Tm.val
  split
  · rename_i h
    refine dOp_mono _ (fun _ => Nat.le_refl _) (fun _ j => ?_) (fun _ _ => Nat.le_refl _) i
    split
    · exact hX (by assumption) j
    · exact hB h j
  · exact dOp_mono _ hA (fun _ _ => Nat.le_refl _) (fun _ _ => Nat.le_refl _) i

theorem Tm.S_val {α : Type} (l : List α) (p : Km) (tm : Tm) (A B X : α → Nat → Nat) (i : Nat) :
    S l (fun a => tm.val p (A a) (B a) (X a) i) =
      tm.val p (fun j => S l fun a => A a j) (fun j => S l fun a => B a j) (fun j => S l fun a => X a j) i := by
  unfold Tm.val
  split
  · rw [S_dOp]
    congr 1
    · funext j; exact S_zero l
    · funext j; split <;> rfl
    · funext j; exact S_zero l
  · rw [S_dOp]
    congr 1
    · funext j; exact S_zero l
    · funext j; exact S_zero l

theorem mem_pw {c : Cl} {j : Nat} {tm : Tm} (h : tm ∈ c.tm j) (hp : tm.pw = true) : c.pw = true := by
  unfold Cl.tm at h
  rw [List.getD_eq_getElem?_getD] at h
  cases hj : c.t[j]? with
  | none => rw [hj] at h; cases h
  | some l =>
    rw [hj] at h
    exact List.any_eq_true.2 ⟨l, List.mem_of_getElem? hj, List.any_eq_true.2 ⟨tm, h, hp⟩⟩

theorem mem_sp {c : Cl} {j : Nat} {tm : Tm} (h : tm ∈ c.tm j) (hp : tm.sp = true) : c.sp = true := by
  unfold Cl.tm at h
  rw [List.getD_eq_getElem?_getD] at h
  cases hj : c.t[j]? with
  | none => rw [hj] at h; cases h
  | some l =>
    rw [hj] at h
    exact List.any_eq_true.2 ⟨l, List.mem_of_getElem? hj, List.any_eq_true.2 ⟨tm, h, hp⟩⟩

theorem dCl_mono (c : Cl) {A B X A' B' X' : Fn} (hA : ∀ j i, A j i ≤ A' j i) (hB : c.pw = true → ∀ j i, B j i ≤ B' j i)
    (hX : c.sp = true → ∀ j i, X j i ≤ X' j i) (j i : Nat) : dCl c A B X j i ≤ dCl c A' B' X' j i :=
  S_mono fun tm h => tm.val_mono c.p (hA _) (fun hp => hB (mem_pw h hp) _) (fun hp => hX (mem_sp h hp) _) i

theorem S_dCl {α : Type} (l : List α) (c : Cl) (A B X : α → Fn) (j i : Nat) :
    S l (fun a => dCl c (A a) (B a) (X a) j i) =
      dCl c (fun j i => S l fun a => A a j i) (fun j i => S l fun a => B a j i) (fun j i => S l fun a => X a j i) j i := by
  unfold dCl
  rw [S_comm]
  apply S_congr; intro tm _
  exact Tm.S_val l c.p tm _ _ _ i

/-! ## A file -/

/-- `N t` are the values after the file with `t` pawns, `X j t` those with a white pawn after `j` and before `t` pawns. -/
def gG : List Cl → (Nat → Fn) → (Nat → Nat → Fn) → Fn
  | [], N, _ => N 0
  | c :: cs, N, X => dCl c (gG cs N X) (gG cs (fun t => N (t + 1)) fun j => X (j + 1)) (gG cs (X 0) fun _ _ _ _ => 0)

theorem S_gG {α : Type} (l : List α) (cs : List Cl) (N : α → Nat → Fn) (X : α → Nat → Nat → Fn) (j i : Nat) :
    S l (fun a => gG cs (N a) (X a) j i) =
      gG cs (fun t j i => S l fun a => N a t j i) (fun k t j i => S l fun a => X a k t j i) j i := by
  induction cs generalizing N X j i with
  | nil => rfl
  | cons c cs ih =>
    simp only [gG]
    rw [S_dCl]
    congr 1
    · funext j i; exact ih _ _ j i
    · funext j i; exact ih _ _ j i
    · funext j i
      rw [ih]
      congr 1
      funext _ _ _ _; exact S_zero l

/-- Only values with at most as many pawns as there are cells for them matter. -/
theorem gG_mono (cs : List Cl) (n : Nat) (hn : cs.countP Cl.pw ≤ n) {N N' : Nat → Fn} {X X' : Nat → Nat → Fn}
    (hN : ∀ t ≤ n, ∀ j i, N t j i ≤ N' t j i) (hX : cs.any Cl.sp = true → ∀ k t, k + t + 1 ≤ n → ∀ j i, X k t j i ≤ X' k t j i)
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
    refine dCl_mono c (ih n (by omega) hN fun h => hX (by rw [h]; exact Bool.or_true _)) (fun hp => ?_) (fun hs => ?_) j i
    · rw [hp] at hn
      simp only [ite_true] at hn
      exact ih (n - 1) (by omega) (fun t ht => hN (t + 1) (by omega)) fun h k t ht => hX (by rw [h]; exact Bool.or_true _) (k + 1) t (by omega)
    · rw [hsp hs] at hn
      simp only [ite_true] at hn
      exact ih (n - 1) (by omega) (fun t ht => hX (by rw [hs]; rfl) 0 t (by omega)) fun _ _ _ _ _ _ => Nat.le_refl _

/-- Weighted sum over the contents of the cells; `w` is the list of the pawns below. -/
def vc7 (Φ : List Bool → Fn) : List Cl → List Bool → Fn
  | [], w => Φ w
  | c :: cs, w => dCl c (vc7 Φ cs w) (fun j i => vc7 Φ cs (w ++ [true]) j i + vc7 Φ cs (w ++ [false]) j i) (vc7 Φ cs (w ++ [true]))

/-- At most one cell with a white pawn only. -/
def one7 : List Cl → Bool
  | [] => true
  | c :: cs => if c.sp then cs.all fun c => !c.sp else one7 cs

theorem one7_none {cs : List Cl} (h : (cs.all fun c => !c.sp) = true) : cs.any Cl.sp = false := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at h
    rw [List.any_cons, h.1, ih h.2]; rfl

/-- The sums over the words of `Q`, exactly. -/
theorem vc7_le (Φ : List Bool → Fn) (cs : List Cl) (Q : Nat → List (List Bool)) (hQ : Ext Q) (N : Nat → Fn) (X : Nat → Nat → Fn)
    (hN : ∀ t j i, S (Q t) (fun w => Φ w j i) ≤ N t j i)
    (hX : cs.any Cl.sp = false ∨ (one7 cs = true ∧ ∀ k t (R : Nat → List (List Bool)), Ext R →
      (∀ f : List Bool → Nat, S (R 0) f = S (Q k) fun w => f (w ++ [true])) → ∀ j i, S (R t) (fun w => Φ w j i) ≤ X k t j i))
    (j i : Nat) : S (Q 0) (fun w => vc7 Φ cs w j i) ≤ gG cs N X j i := by
  induction cs generalizing Q N X j i with
  | nil => exact hN 0 j i
  | cons c cs ih =>
    simp only [vc7, gG]
    rw [S_dCl]
    have tl : cs.any Cl.sp = false ∨ (one7 cs = true ∧ c.sp = false ∧ ∀ k t (R : Nat → List (List Bool)), Ext R →
        (∀ f : List Bool → Nat, S (R 0) f = S (Q k) fun w => f (w ++ [true])) → ∀ j i, S (R t) (fun w => Φ w j i) ≤ X k t j i) := by
      rcases hX with h | ⟨h, h'⟩
      · rw [List.any_cons, Bool.or_eq_false_iff] at h; exact .inl h.2
      · unfold one7 at h
        cases hc : c.sp with
        | true => rw [hc] at h; exact .inl (one7_none h)
        | false => rw [hc] at h; exact .inr ⟨h, rfl, h'⟩
    refine dCl_mono c (fun j i => ih Q hQ N X hN ?_ j i) (fun _ j i => ?_) (fun hs j i => ?_) j i
    · rcases tl with h | ⟨h, _, h'⟩
      · exact .inl h
      · exact .inr ⟨h, h'⟩
    · rw [← hQ 0 fun w => vc7 Φ cs w j i]
      refine ih (fun t => Q (t + 1)) (fun t => hQ (t + 1)) _ _ (fun t => hN (t + 1)) ?_ j i
      rcases tl with h | ⟨h, _, h'⟩
      · exact .inl h
      · exact .inr ⟨h, fun k t R h1 h2 => h' (k + 1) t R h1 h2⟩
    · have hx : one7 (c :: cs) = true ∧ ∀ k t (R : Nat → List (List Bool)), Ext R →
          (∀ f : List Bool → Nat, S (R 0) f = S (Q k) fun w => f (w ++ [true])) → ∀ j i, S (R t) (fun w => Φ w j i) ≤ X k t j i := by
        rcases hX with h | h
        · rw [List.any_cons, hs] at h; cases h
        · exact h
      have h0 : cs.any Cl.sp = false := by
        have := hx.1; unfold one7 at this; rw [hs] at this; exact one7_none this
      -- the words with a white pawn here
      let R : Nat → List (List Bool) := fun t => Nat.rec ((Q 0).map fun w => w ++ [true])
        (fun _ l => l.flatMap fun w => [w ++ [true], w ++ [false]]) t
      have hR : Ext R := fun t f => by
        show S ((R t).flatMap fun w => [w ++ [true], w ++ [false]]) f = _
        simp only [S_flatMap, S_cons, S_nil, Nat.add_zero]
      have hR0 : ∀ f : List Bool → Nat, S (R 0) f = S (Q 0) fun w => f (w ++ [true]) := fun f => S_map _ _ _
      rw [← hR0 fun w => vc7 Φ cs w j i]
      exact ih R hR _ _ (fun t => hx.2 0 t R hR hR0) (.inl h0) j i

/-- State `j` is the combination `mx j` of states; the empty table changes nothing. -/
def mixF (mx : List (List (Nat × Nat))) (N : Fn) : Fn :=
  match mx with | [] => N | _ :: _ => fun j i => S (mx.getD j []) fun y => y.1 * N y.2 i

/-- The states in the combination of `j`. -/
def mixS (mx : List (List (Nat × Nat))) (j j' : Nat) : Prop :=
  match mx with | [] => j' = j | _ :: _ => ∃ y ∈ mx.getD j [], y.2 = j'

theorem mixF_mono (mx : List (List (Nat × Nat))) {N N' : Fn} (j : Nat) (h : ∀ j', mixS mx j j' → ∀ i, N j' i ≤ N' j' i) (i : Nat) :
    mixF mx N j i ≤ mixF mx N' j i := by
  cases mx with
  | nil => exact h j rfl i
  | cons a mx => exact S_mono fun y hy => Nat.mul_le_mul_left _ (h y.2 ⟨y, hy, rfl⟩ i)

theorem S_mixF {α : Type} (l : List α) (mx : List (List (Nat × Nat))) (N : α → Fn) (j i : Nat) :
    S l (fun a => mixF mx (N a) j i) = mixF mx (fun j i => S l fun a => N a j i) j i := by
  cases mx with
  | nil => rfl
  | cons a mx =>
    show S l (fun a' => S ((a :: mx).getD j []) fun y => y.1 * N a' y.2 i) = S ((a :: mx).getD j []) fun y => y.1 * S l fun a => N a y.2 i
    rw [S_comm]
    apply S_congr; intro y _
    exact S_mul_left _ _ _

/-- A file: does `M`'s king stand on it, cells, inner states for each state before it, state after it for each inner state (the value is 0
for the inner states not listed); the states after it are combinations of the states of the next file. -/
structure Fr where
  kg : Bool
  cs : List Cl
  inn : List (List Nat)
  out : List (Option Nat)
  mx : List (List (Nat × Nat))
  deriving DecidableEq, Repr

/-- The value behind the file as a function of the inner state. -/
def Fr.o (f : Fr) (N : Fn) : Fn := fun s i => match f.out.getD s none with | some j => mixF f.mx N j i | none => 0

/-- The states of the next file behind the inner state `s`. -/
def Fr.nx (f : Fr) (s j : Nat) : Prop := ∃ j0, f.out.getD s none = some j0 ∧ mixS f.mx j0 j

theorem Fr.o_mono (f : Fr) {N N' : Fn} (h : ∀ s j, f.nx s j → ∀ i, N j i ≤ N' j i) (s i : Nat) :
    f.o N s i ≤ f.o N' s i := by
  unfold Fr.o
  cases hs : f.out.getD s none with
  | none => exact Nat.le_refl _
  | some j => exact mixF_mono _ _ (fun j' h' => h s j' ⟨j, hs, h'⟩) i

theorem Fr.S_o {α : Type} (l : List α) (f : Fr) (N : α → Fn) (s i : Nat) :
    S l (fun a => f.o (N a) s i) = f.o (fun j i => S l fun a => N a j i) s i := by
  unfold Fr.o; split
  · exact S_mixF _ _ _ _ _
  · exact S_zero l

/-- Conditions on a file: at most 6 cells for pawns, at most one for a white pawn only, none on the file of `M`'s king. -/
def Fr.ok (f : Fr) : Bool :=
  Nat.ble (f.cs.countP Cl.pw) 6 && one7 f.cs && (!f.kg || f.cs.all fun c => !c.sp)

/-- Value of a file, as a function of the values of the ten types. -/
def ET7 (f : Fr) (Ψ : Nat → Fn) (j i : Nat) : Nat :=
  S (f.inn.getD j []) fun s =>
    if f.kg then dOut (gG f.cs (fun t s => dIn (f.o (fun j i => if t < 7 then Ψ t j i else 0) s)) (fun _ _ _ _ => 0) s) i
    else gG f.cs (fun t => f.o fun j i => if t < 7 then Ψ t j i else 0)
      (fun k t => f.o fun j i => if f.cs.any Cl.sp = true ∧ k + t ≤ 5 then Ψ (xt k t) j i else 0) s i

/-- The types that occur in a file. -/
def okT7 (f : Fr) (τ : Nat) : Prop := τ < 7 ∨ (f.kg = false ∧ f.cs.any Cl.sp = true ∧ τ < 10)

/-- The states behind the file. -/
def Fr.st (f : Fr) (j : Nat) : Prop := ∃ s, f.nx s j

theorem ET7_mono (f : Fr) {Ψ Ψ' : Nat → Fn} (h : ∀ τ, okT7 f τ → ∀ j, f.st j → ∀ i, Ψ τ j i ≤ Ψ' τ j i) (j i : Nat) :
    ET7 f Ψ j i ≤ ET7 f Ψ' j i := by
  have h7 : ∀ t s i, f.o (fun j i => if t < 7 then Ψ t j i else 0) s i ≤ f.o (fun j i => if t < 7 then Ψ' t j i else 0) s i := by
    intro t s i
    refine f.o_mono (fun s j hs i => ?_) s i
    split
    · exact h t (.inl (by assumption)) j ⟨s, hs⟩ i
    · exact Nat.le_refl _
  refine S_mono fun s _ => ?_
  split
  · exact dOut_mono (fun i => gG_mono _ _ (Nat.le_refl _) (fun t _ j => dIn_mono (h7 t j)) (fun _ _ _ _ _ _ => Nat.le_refl _) s i) i
  · rename_i hk
    refine gG_mono _ _ (Nat.le_refl _) (fun t _ => h7 t) (fun _ k t _ s i => f.o_mono (fun s j hs i => ?_) s i) s i
    split
    · rename_i h1
      exact h _ (.inr ⟨by simpa using hk, h1.1, xt_lt h1.2⟩) j ⟨s, hs⟩ i
    · exact Nat.le_refl _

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
    · funext _ _ _ _; exact S_zero l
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

/-- The exact value of a file. -/
def fv7 (f : Fr) (Φ : List Bool → Fn) (j i : Nat) : Nat :=
  S (f.inn.getD j []) fun s =>
    if f.kg then dOut (vc7 (fun w s => dIn (f.o (Φ w) s)) f.cs [] s) i else vc7 (fun w => f.o (Φ w)) f.cs [] s i

theorem Wx_unique {Q R : Nat → List (List Bool)} {k : Nat} (hR : Ext R) (h : ∀ f : List Bool → Nat, S (R 0) f = S (Q k) fun w => f (w ++ [true]))
    (hQ : Q = Wd) (t : Nat) (f : List Bool → Nat) : S (R t) f = S (Wx k t) f := by
  subst hQ
  induction t generalizing f with
  | zero => rw [h, (Wx_ext k).2]
  | succ t ih => rw [hR t f, (Wx_ext k).1 t f, ih]

theorem file7_le {f : Fr} (hc : f.ok = true) (Φ : List Bool → Fn) (j i : Nat) :
    fv7 f Φ j i ≤ ET7 f (fun τ j i => S (tw τ) fun w => Φ w j i) j i := by
  simp only [Fr.ok, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hc
  obtain ⟨⟨h1, h2⟩, h3⟩ := hc
  have h1 := Nat.le_of_ble_eq_true h1
  have h7 : ∀ t < 7, tw t = Wd t := fun t ht => by unfold tw; exact ite_eq_left ht
  refine S_mono fun s _ => ?_
  split
  · rename_i hk
    have h3 : f.cs.any Cl.sp = false := by
      rcases h3 with h | h
      · rw [hk] at h; cases h
      · exact one7_none h
    refine dOut_mono (fun i => ?_) i
    have := vc7_le (fun w s => dIn (f.o (Φ w) s)) f.cs Wd Wd_ext (fun t s => dIn (f.o (fun j i => S (Wd t) fun w => Φ w j i) s))
      (fun _ _ _ _ => 0) (fun t s i => by
        rw [S_dIn]; refine dIn_mono (fun i => ?_) i
        rw [Fr.S_o]; exact Nat.le_refl _) (.inl h3) s i
    simp only [Wd, S_cons, S_nil, Nat.add_zero] at this
    refine Nat.le_trans this (gG_mono _ 6 h1 (fun t ht s i => dIn_mono (fun i => ?_) i) (fun h => by rw [h3] at h; cases h) s i)
    refine f.o_mono (fun s j _ i => ?_) s i
    rw [ite_eq_left (by omega)]
    show _ ≤ S (tw t) _
    rw [h7 t (by omega)]; exact Nat.le_refl _
  · have := vc7_le (fun w => f.o (Φ w)) f.cs Wd Wd_ext (fun t => f.o fun j i => S (Wd t) fun w => Φ w j i)
      (fun k t => f.o fun j i => S (Wx k t) fun w => Φ w j i) (fun t s i => by rw [Fr.S_o]; exact Nat.le_refl _)
      (.inr ⟨h2, fun k t R hR h0 s i => by
        rw [Wx_unique hR h0 rfl t, Fr.S_o]; exact Nat.le_refl _⟩) s i
    simp only [Wd, S_cons, S_nil, Nat.add_zero] at this
    refine Nat.le_trans this (gG_mono _ 6 h1 (fun t ht s i => f.o_mono (fun s j _ i => ?_) s i)
      (fun hs k t ht s i => f.o_mono (fun s j _ i => ?_) s i) s i)
    · rw [ite_eq_left (by omega)]
      show _ ≤ S (tw t) _
      rw [h7 t (by omega)]; exact Nat.le_refl _
    · rw [ite_eq_left ⟨hs, by omega⟩]; exact Wx_xt k t (by omega) _

/-! ## Several files -/

/-- Exact value of the last `k` files. -/
def VF7 (H : PS → Nat → Nat) (fl : Nat → Fr) : Nat → PS → Fn
  | 0, π => fun _ i => H π i
  | k + 1, π => fv7 (fl (7 - k)) fun w => VF7 H fl k (act (7 - k) π w)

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

def FlOK7 (fl : Nat → Fr) : Prop := ∀ d < 8, (fl d).ok = true

theorem VF7_le (H : PS → Nat → Nat) {fl : Nat → Fr} (hf : FlOK7 fl) (k : Nat) (π : PS) (j i : Nat) :
    VF7 H fl k π j i ≤ TT7 fl k (UU H k π) j i := by
  induction k generalizing π j i with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    simp only [VF7, TT7]
    refine Nat.le_trans (file7_le (hf (7 - k) (by omega)) _ j i) (ET7_mono _ (fun τ _ j _ i => ?_) j i)
    refine Nat.le_trans (S_mono fun w _ => ih _ j i) ?_
    rw [S_TT7]
    exact Nat.le_refl _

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

theorem VF7_le_HC {H : PS → Nat → Nat} {B : Mch} {top : Nat → Nat → Nat} {fl : Nat → Fr} (hf : FlOK7 fl) {k t E E' : Nat} {π : PS}
    (h : ∀ κ, Adm7 fl k κ → ∀ i, E * UU H k π κ i ≤ E' * CC B top k t κ i) (j i : Nat) :
    E * VF7 H fl k π j i ≤ E' * HC7 B top fl k t j i := by
  refine Nat.le_trans (Nat.mul_le_mul_left E (VF7_le H hf k π j i)) ?_
  rw [HC7_eq, ← TT7_smul, ← TT7_smul]
  exact TT7_mono fl k h j i

/-- The value depends only on the files still to come. -/
theorem HC7_congr (B : Mch) (top : Nat → Nat → Nat) (fl fl' : Nat → Fr) (k : Nat)
    (h : ∀ d < k, fl (7 - d) = fl' (7 - d)) : HC7 B top fl k = HC7 B top fl' k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext t
    simp only [HC7]
    rw [h k (by omega), ih fun d hd => h d (by omega)]

end Chess.R7
