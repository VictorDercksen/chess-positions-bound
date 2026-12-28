import ChessBound.R7Ops
import ChessBound.R6Step
/-!
# The step in the form of the evaluation

A vector is a tree over the functions of the machine; an entry is the tree of the values of up to eight states. `StA g Q` computes the
arguments of all types for the state with the projection `g`; `Z G A0 .. A7` applies the function `G` of a file to the arguments of eight
states. Both are written out once for every table; `G` is written out for every file.
-/

namespace Chess.R7
open Count R5 R6

/-! ## Only some arguments matter -/

theorem uET_congr (M : Nat → Nat) (f : Fr) {A A' : Nat → Nat → Nat} (h : ∀ τ < 10, ∀ j, f.st j → A τ j = A' τ j) (j : Nat) :
    uET M f A j = uET M f A' j := by
  have ho : ∀ τ < 10, uo f (A τ) = uo f (A' τ) := by
    intro τ hτ; funext s
    unfold uo
    cases hs : f.out.getD s none with
    | none => rfl
    | some j => exact h τ hτ j ⟨s, hs⟩
  have h1 : (fun t s => match Nat.blt t 7 with | true => uo f (A t) s | false => 0) =
      (fun t s => match Nat.blt t 7 with | true => uo f (A' t) s | false => 0) := by
    funext t s
    cases ht : Nat.blt t 7 with
    | false => rfl
    | true => rw [ho t (by have := Nat.le_of_ble_eq_true ht; omega)]
  have h2 : (fun k t s => match f.cs.any Cl.sp && Nat.ble (k + t) 5 with | true => uo f (A (xt k t)) s | false => 0) =
      (fun k t s => match f.cs.any Cl.sp && Nat.ble (k + t) 5 with | true => uo f (A' (xt k t)) s | false => 0) := by
    funext k t s
    cases ht : f.cs.any Cl.sp && Nat.ble (k + t) 5 with
    | false => rfl
    | true =>
      rw [Bool.and_eq_true] at ht
      rw [ho _ (xt_lt (Nat.le_of_ble_eq_true ht.2))]
  have h3 : uIn M f A = uIn M f A' := by
    funext s
    unfold uIn
    cases f.kg with
    | true =>
      have h1' : (fun t s => pIn M (match Nat.blt t 7 with | true => uo f (A t) s | false => 0)) =
          (fun t s => pIn M (match Nat.blt t 7 with | true => uo f (A' t) s | false => 0)) := by
        funext t s; exact congrArg (pIn M) (congrFun (congrFun h1 t) s)
      exact congrArg (pOut M) (congrFun (congrFun (congrArg (uG M f.cs) h1') _) s)
    | false => exact congrFun (congr (congrArg (uG M f.cs) h1) h2) s
  unfold uET
  rw [h3]

/-! ## The arguments -/

/-- The arguments of a function for all types. -/
noncomputable def argT (sb : Nat) (V : Nat → Nat) (R : BR) : P Nat 4 := trP 4 fun τ => if τ < 10 then rnd7 sb (sm7 V (R.2.getD τ [])) else 0

theorem argT_get (sb : Nat) (V : Nat → Nat) (R : BR) {τ : Nat} (h : τ < 10) : (argT sb V R).get τ = rnd7 sb (sm7 V (R.2.getD τ [])) := by
  unfold argT
  rw [trP_get _ _ _ (by omega), ite_eq_left h]

/-- `StA` computes the arguments for the functions with the data `rows`. -/
def AOK {n n' : Nat} (sb : Nat) (rows : P BR n) (StA : (P Nat 3 → Nat) → P (P Nat 3) n' → P (P Nat 4) n) : Prop :=
  ∀ g Q, StA g Q = P.map (argT sb fun t => g (Q.get t)) rows

/-- Eight entries as a tree. -/
abbrev mk8 {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 : α) : P α 3 := (((a0, a4), (a2, a6)), ((a1, a5), (a3, a7)))

def zip8 {α β : Type} (G : P α 3 → β) : {n : Nat} → (a0 a1 a2 a3 a4 a5 a6 a7 : P α n) → P β n
  | 0, a0, a1, a2, a3, a4, a5, a6, a7 => G (mk8 a0 a1 a2 a3 a4 a5 a6 a7)
  | _ + 1, a0, a1, a2, a3, a4, a5, a6, a7 =>
    (zip8 G a0.1 a1.1 a2.1 a3.1 a4.1 a5.1 a6.1 a7.1, zip8 G a0.2 a1.2 a2.2 a3.2 a4.2 a5.2 a6.2 a7.2)

theorem zip8_get {α β : Type} (G : P α 3 → β) {n : Nat} (a0 a1 a2 a3 a4 a5 a6 a7 : P α n) (t : Nat) :
    (zip8 G a0 a1 a2 a3 a4 a5 a6 a7).get t =
      G (mk8 (a0.get t) (a1.get t) (a2.get t) (a3.get t) (a4.get t) (a5.get t) (a6.get t) (a7.get t)) := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    simp only [zip8, P.get]
    split
    · exact ih _ _ _ _ _ _ _ _ _
    · exact ih _ _ _ _ _ _ _ _ _

abbrev ZT (n : Nat) : Type := (P (P Nat 4) 3 → P Nat 3) → (a0 a1 a2 a3 a4 a5 a6 a7 : P (P Nat 4) n) → P (P Nat 3) n

def ZOK {n : Nat} (Z : ZT n) : Prop := ∀ G a0 a1 a2 a3 a4 a5 a6 a7, Z G a0 a1 a2 a3 a4 a5 a6 a7 = zip8 G a0 a1 a2 a3 a4 a5 a6 a7

/-- One block of a step: slot `i` of the arguments is computed from the vector `Qi` with the projection `gi`; the state `j` behind the file
has the slot `sl j`. Entry `i` of the result is the state `L i` before the file. -/
theorem blk {n n' sb s : Nat} {rows : P BR n} {StA : (P Nat 3 → Nat) → P (P Nat 3) n' → P (P Nat 4) n} {Z : ZT n} {f : Fr} {sl : Nat → Nat}
    {L : List (Option Nat)} {G : P (P Nat 4) 3 → P Nat 3} (hA : AOK sb rows StA) (hZ : ZOK Z) (hG : GOK f s 3 3 sl L G)
    {V : Nat → Nat → Nat} {g0 g1 g2 g3 g4 g5 g6 g7 : P Nat 3 → Nat} {Q0 Q1 Q2 Q3 Q4 Q5 Q6 Q7 : P (P Nat 3) n'}
    (hV : ∀ j, f.st j → ∀ t, V j t = (mk8 (g0 (Q0.get t)) (g1 (Q1.get t)) (g2 (Q2.get t)) (g3 (Q3.get t)) (g4 (Q4.get t)) (g5 (Q5.get t))
      (g6 (Q6.get t)) (g7 (Q7.get t)) : P Nat 3).get (sl j)) (hsl : ∀ j, f.st j → sl j < 8)
    (t i j : Nat) (hi : i < 8) (hj : L.getD i none = some j) :
    ((Z G (StA g0 Q0) (StA g1 Q1) (StA g2 Q2) (StA g3 Q3) (StA g4 Q4) (StA g5 Q5) (StA g6 Q6) (StA g7 Q7)).get t).get i =
      leaf7 MM sb s f V ((rows.get t).2) j := by
  rw [hZ, zip8_get, hG _ i hi j hj]
  simp only [hA _ _, P.get_map]
  unfold leaf7
  congr 1
  refine uET_congr _ _ (fun τ hτ j hj => ?_) j
  have h8 := hsl j hj
  have hv := hV j hj
  unfold arg7
  have key : ∀ (g : P Nat 3 → Nat) (Q : P (P Nat 3) n'), (∀ t, V j t = g (Q.get t)) →
      (argT sb (fun t => g (Q.get t)) (rows.get t)).get τ = rnd7 sb (sm7 (V j) ((rows.get t).2.getD τ [])) := by
    intro g Q h
    rw [argT_get _ _ _ hτ, show V j = fun t => g (Q.get t) from funext h]
  generalize hq : sl j = q at h8 hv ⊢
  match q, h8 with
  | 0, _ => exact key g0 Q0 hv
  | 1, _ => exact key g1 Q1 hv
  | 2, _ => exact key g2 Q2 hv
  | 3, _ => exact key g3 Q3 hv
  | 4, _ => exact key g4 Q4 hv
  | 5, _ => exact key g5 Q5 hv
  | 6, _ => exact key g6 Q6 hv
  | 7, _ => exact key g7 Q7 hv

/-! ## Forms that the kernel unfolds quickly -/

noncomputable section

abbrev gtQ7 (α : Type) (n : Nat) : P α n → Nat → α :=
  @Nat.rec (fun n => P α n → Nat → α) (fun a _ => a)
    (fun _ ih p i => @Bool.rec (fun _ => α) (ih p.2 (Nat.div i 2)) (ih p.1 (Nat.div i 2)) (Nat.beq (Nat.mod i 2) 0)) n

theorem gtQ7_eq {α : Type} {n : Nat} (V : P α n) (i : Nat) : gtQ7 α n V i = V.get i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    show @Bool.rec (fun _ => α) (gtQ7 α n V.2 (Nat.div i 2)) (gtQ7 α n V.1 (Nat.div i 2)) (Nat.beq (Nat.mod i 2) 0) = _
    rw [ih, ih]
    show _ = match Nat.beq (Nat.mod i 2) 0 with
      | true => P.get V.1 (Nat.div i 2)
      | false => P.get V.2 (Nat.div i 2)
    cases Nat.beq (Nat.mod i 2) 0 <;> rfl

abbrev tmQ7 (n : Nat) (g : P Nat 3 → Nat) (Q : P (P Nat 3) n) (y : Nat × Nat) : Nat :=
  @Prod.rec Nat Nat (fun _ => Nat) (fun m t =>
    @Bool.rec (fun _ => Nat) (Nat.mul m (g (gtQ7 (P Nat 3) n Q t))) (g (gtQ7 (P Nat 3) n Q t)) (Nat.beq m 1)) y

abbrev smQ7 (n : Nat) (g : P Nat 3 → Nat) (Q : P (P Nat 3) n) (l : List (Nat × Nat)) : Nat :=
  @List.rec (Nat × Nat) (fun _ => Nat) 0 (fun y l _ =>
    @List.rec (Nat × Nat) (fun _ => Nat → Nat) (fun a => a) (fun y _ ih a => ih (Nat.add a (tmQ7 n g Q y))) l (tmQ7 n g Q y)) l

theorem tmQ7_eq {n : Nat} (g : P Nat 3 → Nat) (Q : P (P Nat 3) n) (y : Nat × Nat) : tmQ7 n g Q y = tm7 (fun t => g (Q.get t)) y := by
  obtain ⟨m, t⟩ := y
  show @Bool.rec (fun _ => Nat) (Nat.mul m (g (gtQ7 _ n Q t))) (g (gtQ7 _ n Q t)) (Nat.beq m 1) = _
  unfold tm7
  rw [gtQ7_eq]
  cases h : Nat.beq m 1 <;> simp only

theorem smQ7_eq {n : Nat} (g : P Nat 3 → Nat) (Q : P (P Nat 3) n) (l : List (Nat × Nat)) :
    smQ7 n g Q l = sm7 (fun t => g (Q.get t)) l := by
  have h : ∀ (l : List (Nat × Nat)) a, @List.rec (Nat × Nat) (fun _ => Nat → Nat) (fun a => a) (fun y _ ih a => ih (Nat.add a (tmQ7 n g Q y))) l a
      = l.foldl (fun s y => Nat.add s (tm7 (fun t => g (Q.get t)) y)) a := by
    intro l
    induction l with
    | nil => intro a; rfl
    | cons y l ih => intro a; rw [List.foldl_cons, ← ih, ← tmQ7_eq]
  cases l with
  | nil => rfl
  | cons y l => exact (h l _).trans (by rw [tmQ7_eq]; rfl)

abbrev arQ7 (sb n : Nat) (g : P Nat 3 → Nat) (Q : P (P Nat 3) n) (l : List (List (Nat × Nat))) (τ : Nat) : Nat :=
  Nat.land (Nat.shiftRight (Nat.add (smQ7 n g Q (ntQ _ l τ)) (Nat.mul rp7 (2 ^ sb - 1))) sb) (Nat.mul rpL (2 ^ (W - sb) - 1))

abbrev mk16 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : Nat) : P Nat 4 :=
  let z : Nat := 0
  ((((a0, a8), (a4, z)), ((a2, z), (a6, z))), (((a1, a9), (a5, z)), ((a3, z), (a7, z))))

/-- `argT` written out. -/
abbrev argQ7 (sb n : Nat) (g : P Nat 3 → Nat) (Q : P (P Nat 3) n) (R : BR) : P Nat 4 :=
  let a : Nat → Nat := arQ7 sb n g Q R.2
  mk16 (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) (a 7) (a 8) (a 9)

theorem argQ7_eq (sb : Nat) {n : Nat} (g : P Nat 3 → Nat) (Q : P (P Nat 3) n) : argQ7 sb n g Q = argT sb fun t => g (Q.get t) := by
  funext R
  have h : ∀ τ, arQ7 sb n g Q R.2 τ = rnd7 sb (sm7 (fun t => g (Q.get t)) (R.2.getD τ [])) := by
    intro τ
    rw [← rndG_eq]
    show Nat.land (Nat.shiftRight (Nat.add (smQ7 n g Q (ntQ _ R.2 τ)) (Nat.mul rp7 (2 ^ sb - 1))) sb) (Nat.mul rpL (2 ^ (W - sb) - 1)) = _
    rw [smQ7_eq, ntQ_eq]; rfl
  show mk16 (arQ7 sb n g Q R.2 0) (arQ7 sb n g Q R.2 1) (arQ7 sb n g Q R.2 2) (arQ7 sb n g Q R.2 3) (arQ7 sb n g Q R.2 4)
    (arQ7 sb n g Q R.2 5) (arQ7 sb n g Q R.2 6) (arQ7 sb n g Q R.2 7) (arQ7 sb n g Q R.2 8) (arQ7 sb n g Q R.2 9) = _
  simp only [h]
  rfl

theorem AOK.of {n n' sb : Nat} {rows : P BR n} {StA : (P Nat 3 → Nat) → P (P Nat 3) n' → P (P Nat 4) n}
    (h : ∀ g Q, StA g Q = P.map (argQ7 sb n' g Q) rows) : AOK sb rows StA := fun g Q => by rw [h, argQ7_eq]

end

end Chess.R7
