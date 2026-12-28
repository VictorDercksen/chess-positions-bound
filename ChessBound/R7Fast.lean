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

/-- The set `T` of inner states is closed under the cells. -/
def clB (cs : List Cl) (T : List Nat) : Bool := cs.all fun c => T.all fun s => (c.tm s).all fun tm => T.contains tm.j

theorem uG_congr (M : Nat → Nat) (T : List Nat) (cs : List Cl) (hc : clB cs T = true) {N N' : Nat → Nat → Nat} {X X' : Nat → Nat → Nat → Nat}
    (hN : ∀ t, ∀ j ∈ T, N t j = N' t j) (hX : ∀ k t, ∀ j ∈ T, X k t j = X' k t j) (j : Nat) (hj : j ∈ T) :
    uG M cs N X j = uG M cs N' X' j := by
  induction cs generalizing N N' X X' j with
  | nil => exact hN 0 j hj
  | cons c cs ih =>
    unfold clB at hc
    rw [List.all_cons, Bool.and_eq_true] at hc
    have hs := List.all_eq_true.1 (List.all_eq_true.1 hc.1 j hj)
    simp only [uG, uL_eq]
    apply S_congr; intro tm htm
    have h : tm.j ∈ T := List.contains_iff_mem.1 (hs tm htm)
    rw [ih hc.2 hN hX tm.j h, ih hc.2 (fun t => hN (t + 1)) (fun k => hX (k + 1)) tm.j h,
      ih hc.2 (hX 0) (fun _ _ _ _ => rfl) tm.j h]

theorem uET_congr (M : Nat → Nat) (f : Fr) (T : List Nat) (hc : clB f.cs T = true) {A A' : Nat → Nat → Nat}
    (h : ∀ τ < 10, ∀ s ∈ T, ∀ j, f.out.getD s none = some j → A τ j = A' τ j) (j : Nat) (hj : ∀ s ∈ f.inn.getD j [], s ∈ T) :
    uET M f A j = uET M f A' j := by
  have ho : ∀ τ < 10, ∀ s ∈ T, uo f (A τ) s = uo f (A' τ) s := by
    intro τ hτ s hs
    unfold uo
    cases hs' : f.out.getD s none with
    | none => rfl
    | some j => exact h τ hτ s hs j hs'
  have h1 : ∀ t, ∀ s ∈ T, (match Nat.blt t 7 with | true => uo f (A t) s | false => 0) =
      (match Nat.blt t 7 with | true => uo f (A' t) s | false => 0) := by
    intro t s hs
    cases ht : Nat.blt t 7 with
    | false => rfl
    | true => exact ho t (by have := Nat.le_of_ble_eq_true ht; omega) s hs
  have h2 : ∀ k t, ∀ s ∈ T, (match f.cs.any Cl.sp && Nat.ble (k + t) 5 with | true => uo f (A (xt k t)) s | false => 0) =
      (match f.cs.any Cl.sp && Nat.ble (k + t) 5 with | true => uo f (A' (xt k t)) s | false => 0) := by
    intro k t s hs
    cases ht : f.cs.any Cl.sp && Nat.ble (k + t) 5 with
    | false => rfl
    | true =>
      rw [Bool.and_eq_true] at ht
      exact ho _ (xt_lt (Nat.le_of_ble_eq_true ht.2)) s hs
  have h3 : ∀ s ∈ T, uIn M f A s = uIn M f A' s := by
    intro s hs
    unfold uIn
    cases f.kg with
    | true => exact congrArg (pOut M) (uG_congr M T f.cs hc (fun t s hs => congrArg (pIn M) (h1 t s hs)) (fun _ _ _ _ => rfl) s hs)
    | false => exact uG_congr M T f.cs hc h1 h2 s hs
  rw [uET_eq, uET_eq]
  exact S_congr fun s hs => h3 s (hj s hs)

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

/-- Conditions on a block: `T` inner states, `Lo` states before the file, `src` the states behind it in the slots `σ`. -/
def blB (f : Fr) (T : List Nat) (Lo : List (Option Nat)) (σ : Nat → Nat) (src : List Nat) : Bool :=
  clB f.cs T && (Lo.all fun o => match o with | some j => (f.inn.getD j []).all fun s => T.contains s | none => true) &&
    T.all fun s => match f.out.getD s none with | some j => Nat.blt (σ j) 8 && Nat.beq (src.getD (σ j) 0) j | none => true

/-- One block of a step: slot `i` of the arguments is computed from the vector `Qi` with the projection `gi`, it holds the state `src i`. Entry
`i` of the result is the state `L i` before the file. -/
theorem blk {n n' sb s : Nat} {rows : P BR n} {StA : (P Nat 3 → Nat) → P (P Nat 3) n' → P (P Nat 4) n} {Z : ZT n} {f : Fr} {σ : Nat → Nat}
    {L : List (Option Nat)} {G : P (P Nat 4) 3 → P Nat 3} (hA : AOK sb rows StA) (hZ : ZOK Z) (hG : GOK f s 3 3 σ L G)
    {V : Nat → Nat → Nat} {g0 g1 g2 g3 g4 g5 g6 g7 : P Nat 3 → Nat} {Q0 Q1 Q2 Q3 Q4 Q5 Q6 Q7 : P (P Nat 3) n'}
    {c0 c1 c2 c3 c4 c5 c6 c7 : Nat}
    (hV : ∀ t, V c0 t = g0 (Q0.get t) ∧ V c1 t = g1 (Q1.get t) ∧ V c2 t = g2 (Q2.get t) ∧ V c3 t = g3 (Q3.get t) ∧
      V c4 t = g4 (Q4.get t) ∧ V c5 t = g5 (Q5.get t) ∧ V c6 t = g6 (Q6.get t) ∧ V c7 t = g7 (Q7.get t))
    {T : List Nat} (hB : blB f T L σ [c0, c1, c2, c3, c4, c5, c6, c7] = true)
    (t i j : Nat) (hi : i < 8) (hj : L.getD i none = some j) :
    ((Z G (StA g0 Q0) (StA g1 Q1) (StA g2 Q2) (StA g3 Q3) (StA g4 Q4) (StA g5 Q5) (StA g6 Q6) (StA g7 Q7)).get t).get i =
      leaf7 MM sb s f V ((rows.get t).2) j := by
  rw [blB, Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at hB
  obtain ⟨⟨h1, h2⟩, h3⟩ := hB
  rw [hZ, zip8_get, hG _ i hi j hj]
  simp only [hA _ _, P.get_map]
  unfold leaf7
  congr 1
  refine uET_congr _ _ T h1 (fun τ hτ s hs j hj => ?_) j ?_
  · have h4 := h3 s hs
    rw [hj] at h4
    simp only [Bool.and_eq_true] at h4
    have h8 := Nat.le_of_ble_eq_true h4.1
    have h9 := Nat.eq_of_beq_eq_true h4.2
    unfold arg7
    have key : ∀ (g : P Nat 3 → Nat) (Q : P (P Nat 3) n') c, c = j → (∀ t, V c t = g (Q.get t)) →
        (argT sb (fun t => g (Q.get t)) (rows.get t)).get τ = rnd7 sb (sm7 (V j) ((rows.get t).2.getD τ [])) := by
      intro g Q c hc h
      subst hc
      rw [argT_get _ _ _ hτ, show V c = fun t => g (Q.get t) from funext h]
    generalize σ j = q at h8 h9 ⊢
    match q, h8 with
    | 0, _ => exact key g0 Q0 c0 h9 fun t => (hV t).1
    | 1, _ => exact key g1 Q1 c1 h9 fun t => (hV t).2.1
    | 2, _ => exact key g2 Q2 c2 h9 fun t => (hV t).2.2.1
    | 3, _ => exact key g3 Q3 c3 h9 fun t => (hV t).2.2.2.1
    | 4, _ => exact key g4 Q4 c4 h9 fun t => (hV t).2.2.2.2.1
    | 5, _ => exact key g5 Q5 c5 h9 fun t => (hV t).2.2.2.2.2.1
    | 6, _ => exact key g6 Q6 c6 h9 fun t => (hV t).2.2.2.2.2.2.1
    | 7, _ => exact key g7 Q7 c7 h9 fun t => (hV t).2.2.2.2.2.2.2
  · have h5 : some j ∈ L := by
      rw [List.getD_eq_getElem?_getD] at hj
      cases h : L[i]? with
      | none => rw [h] at hj; cases hj
      | some o => rw [h] at hj; rw [show o = some j from hj] at h; exact List.mem_of_getElem? h
    have h6 := h2 _ h5
    simp only [List.all_eq_true] at h6
    exact fun s hs => List.contains_iff_mem.1 (h6 s hs)

/-! ## Combinations -/

section
variable (ad ml sr ld : Nat → Nat → Nat)

noncomputable def smG7 (V : Nat → Nat) (l : List (Nat × Nat)) : Nat :=
  match l with
  | [] => 0
  | y :: l => l.foldl (fun s y => ad s (mulG ml y.1 (V y.2))) (mulG ml y.1 (V y.2))

/-- The combinations `L` of up to 64 states. -/
noncomputable def MG (s : Nat) (mx : List (List (Nat × Nat))) (x : P (P Nat 3) 3) (L : List (Option Nat)) : P Nat 3 :=
  trP 3 fun i => match L.getD i none with
    | some j => rndG ad sr ld s (smG7 ad ml (fun j => (x.get (Nat.div j 8)).get (Nat.mod j 8)) (mx.getD j []))
    | none => 0
end

def XOK (s : Nat) (mx : List (List (Nat × Nat))) (L : List (Option Nat)) (F : P (P Nat 3) 3 → P Nat 3) : Prop :=
  ∀ x, ∀ i < 8, ∀ j, L.getD i none = some j →
    (F x).get i = rnd7 s (sm7 (fun j => (x.get (j / 8)).get (j % 8)) (mx.getD j []))

theorem XOK.of {s : Nat} {mx : List (List (Nat × Nat))} {L : List (Option Nat)} {F : P (P Nat 3) 3 → P Nat 3}
    (h : ∀ x, F x = MG Nat.add Nat.mul Nat.shiftRight Nat.land s mx x L) : XOK s mx L F := by
  intro x i hi j hj
  rw [h]
  unfold MG
  rw [trP_get 3 _ _ hi, hj]
  show rndG _ _ _ _ _ = _
  rw [rndG_eq]
  congr 1

abbrev YT (n : Nat) : Type := (P (P Nat 3) 3 → P Nat 3) → (a0 a1 a2 a3 a4 a5 a6 a7 : P (P Nat 3) n) → P (P Nat 3) n

def YOK {n : Nat} (Z : YT n) : Prop := ∀ G a0 a1 a2 a3 a4 a5 a6 a7, Z G a0 a1 a2 a3 a4 a5 a6 a7 = zip8 G a0 a1 a2 a3 a4 a5 a6 a7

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
