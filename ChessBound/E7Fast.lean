import ChessBound.E7Step
/-!
# The step in the form of the evaluation, forced pawns also on the file of `M`'s king

Parts of `R7Ops`, `R7Fast`, `R7Pair`, `R7Feq` for the functions of `E7Step`, with the same names.
-/

namespace Chess.R7.Ep
open Count R5 R6

noncomputable section
variable (ad ml sr sl ld : Nat → Nat → Nat)

def uInG (M : Nat → Nat) (kg : Bool) (cs : List Cl) (out : List (Option Nat)) (A : Nat → Nat → Nat) (s : Nat) : Nat :=
  let o := fun (N : Nat → Nat) (s : Nat) => match out.getD s none with | some j => N j | none => 0
  match kg with
  | true => pOutG ad sr sl ld M (uGG ad ml sr sl ld M cs
      (fun t s => pInG ml sr ld M (match Nat.blt t 7 with | true => o (A t) s | false => 0))
      (fun k t s => pInG ml sr ld M (match cs.any Cl.sp && Nat.ble (k + t) 5 with | true => o (A (xt k t)) s | false => 0)) s)
  | false => uGG ad ml sr sl ld M cs (fun t s => match Nat.blt t 7 with | true => o (A t) s | false => 0)
      (fun k t s => match cs.any Cl.sp && Nat.ble (k + t) 5 with | true => o (A (xt k t)) s | false => 0) s

noncomputable def uETG (M : Nat → Nat) (f : Fr) (A : Nat → Nat → Nat) (j : Nat) : Nat :=
  match f.inn.getD j [] with
  | [] => 0
  | s :: l => l.foldl (fun a s => ad a (uInG ad ml sr sl ld M f.kg f.cs f.out A s)) (uInG ad ml sr sl ld M f.kg f.cs f.out A s)

/-- The states `L` of a file; the arguments are a tree, first the place `σ j` of the state `j` behind the file, then the type. -/
noncomputable def GG (M : Nat → Nat) (f : Fr) (s : Nat) (a b : Nat) (σ : Nat → Nat) (x : P (P Nat 4) a) (L : List (Option Nat)) : P Nat b :=
  trP b (fun i => match L.getD i none with
    | some j => rndG ad sr ld s (uETG ad ml sr sl ld M f (fun τ j => (x.get (σ j)).get τ) j)
    | none => 0)
end

theorem uETG_eq (M : Nat → Nat) (f : Fr) (A : Nat → Nat → Nat) (j : Nat) :
    uETG Nat.add Nat.mul Nat.shiftRight Nat.shiftLeft Nat.land M f A j = uET M f A j := by
  have h : uInG Nat.add Nat.mul Nat.shiftRight Nat.shiftLeft Nat.land M f.kg f.cs f.out A = uIn M f A := by
    funext s
    unfold uInG uIn
    cases f.kg with
    | true => simp only [uGG_eq]; rfl
    | false => simp only [uGG_eq]; rfl
  unfold uETG uET
  rw [h]
  cases f.inn.getD j [] <;> rfl

/-- The function `G` computes the states `L` of the file `f`: entry `i` of the result is state `L i`. -/
def GOK (f : Fr) (s a b : Nat) (σ : Nat → Nat) (L : List (Option Nat)) (G : P (P Nat 4) a → P Nat b) : Prop :=
  ∀ x, ∀ i < 2 ^ b, ∀ j, L.getD i none = some j → (G x).get i = rnd7 s (uET MM f (fun τ j => (x.get (σ j)).get τ) j)

theorem GOK.of {f : Fr} {s a b : Nat} {σ : Nat → Nat} {L : List (Option Nat)} {G : P (P Nat 4) a → P Nat b}
    (h : ∀ x, G x = GG Nat.add Nat.mul Nat.shiftRight Nat.shiftLeft Nat.land MM f s a b σ x L) : GOK f s a b σ L G := by
  intro x i hi j hj
  rw [h]
  unfold GG
  rw [trP_get _ _ _ hi, hj]
  show rndG _ _ _ _ _ = _
  rw [rndG_eq, uETG_eq]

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
    | true => exact congrArg (pOut M) (uG_congr M T f.cs hc (fun t s hs => congrArg (pIn M) (h1 t s hs)) (fun k t s hs => congrArg (pIn M) (h2 k t s hs)) s hs)
    | false => exact uG_congr M T f.cs hc h1 h2 s hs
  rw [uET_eq, uET_eq]
  exact S_congr fun s hs => h3 s (hj s hs)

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

/-- One block of a file; `V` are the values of the combinations behind the file. -/
theorem T7.blk {n n' : Nat} {B : Mch} {sb m m' : Nat} {rows : P BR n} {StA : (P Nat 3 → Nat) → P (P Nat 3) n' → P (P Nat 4) n}
    {Z : ZT n} (k : Nat) (hT : T7 B sb (7 - k) m m' rows StA Z) {top : Nat → Nat → Nat} {fl : Nat → Fr} {f : Fr}
    (hfl : (fl (7 - k)).base = f) {mx : List (List (Nat × Nat))} (hmx : (fl (7 - k)).mx = mx)
    {L L' : List Nat} {Lo : List (Option Nat)} {s δ e : Nat} {G : P (P Nat 4) 3 → P Nat 3} {V : Nat → Nat → Nat}
    (hV : VecS m' L' V (fun t => mixF mx (HC7 B top fl k t)) e) {σ : Nat → Nat} (hG : GOK f s 3 3 σ Lo G) (hf : frB f s δ L' = true)
    {g0 g1 g2 g3 g4 g5 g6 g7 : P Nat 3 → Nat} {Q0 Q1 Q2 Q3 Q4 Q5 Q6 Q7 : P (P Nat 3) n'} {c0 c1 c2 c3 c4 c5 c6 c7 : Nat}
    (hS : ∀ t, V c0 t = g0 (Q0.get t) ∧ V c1 t = g1 (Q1.get t) ∧ V c2 t = g2 (Q2.get t) ∧ V c3 t = g3 (Q3.get t) ∧
      V c4 t = g4 (Q4.get t) ∧ V c5 t = g5 (Q5.get t) ∧ V c6 t = g6 (Q6.get t) ∧ V c7 t = g7 (Q7.get t))
    {T : List Nat} (hB : blB f T Lo σ [c0, c1, c2, c3, c4, c5, c6, c7] = true) {Qs : List (P (P Nat 3) n)} (b : Nat)
    (hQ : Qs.getD b (zP n) = Z G (StA g0 Q0) (StA g1 Q1) (StA g2 Q2) (StA g3 Q3) (StA g4 Q4) (StA g5 Q5) (StA g6 Q6) (StA g7 Q7))
    (hL : lbB b L Lo = true) : VecP (Pb7 + δ) m L (VB Qs) (HC7 B top fl (k + 1)) (e * 2 ^ (sb + s)) := by
  subst hfl hmx
  rw [lbB, List.all_eq_true] at hL
  refine VecS.step (rows := fun t => (rows.get t).2) MM_ok (fun t _ => hT.B t) hT.R hT.s hf hV fun t _ j hj => ?_
  have h := hL j hj
  rw [Bool.and_eq_true] at h
  unfold VB
  rw [Nat.eq_of_beq_eq_true h.1, hQ]
  exact Chess.R7.Ep.blk hT.A hT.Z hG hS hB t (j % 8) j (by omega) (of_decide_eq_true h.2)

theorem VecS.top {n m : Nat} {B : Mch} {fl : Nat → Fr} {T : P (P Nat 5) n} {Q : P (P Nat 3) n}
    (h : ∀ t < m, topB7 (T.get t) (Q.get t).1.1.1 = true) : VecS m [0] (V8 Q) (HC7 B (topG T) fl 0) 1 := by
  refine ⟨fun t _ i => topG T t i, fun t ht j hj => ?_⟩
  have hj0 : j = 0 := by simpa using hj
  subst hj0
  have h : (((List.range 28).all fun n => Nat.ble ((T.get t).get n) (2 ^ Pb7)) &&
    Nat.beq (Q.get t).1.1.1 (S (List.range 28) fun n => (T.get t).get n * rep 8 * (2 ^ W) ^ (8 * n))) = true := h t ht
  rw [Bool.and_eq_true, List.all_eq_true] at h
  have h1 : ∀ i, topG T t i ≤ 2 ^ Pb7 := by
    intro i; unfold topG; split
    · exact Nat.le_of_ble_eq_true (h.1 _ (List.mem_range.2 (by omega)))
    · exact Nat.zero_le _
  refine ⟨⟨?_, h1, fun i hi => ite_eq_right (by omega), by decide⟩, fun i => by rw [Nat.one_mul]; exact Nat.le_refl _⟩
  have e : V8 Q 0 t = S (List.range 224) fun i => topG T t i * (2 ^ W) ^ i := by
    show (Q.get t).1.1.1 = _
    rw [Nat.eq_of_beq_eq_true h.2, show 224 = 8 * 28 from rfl, S_blocks]
    apply S_congr; intro n hn
    have hn := List.mem_range.1 hn
    unfold rep
    rw [Nat.mul_right_comm, ← S_mul_left]
    apply S_congr; intro i hi
    have hi := List.mem_range.1 hi
    unfold topG
    rw [ite_eq_left (by omega), show (8 * n + i) / 8 = n by omega, Nat.pow_add, Nat.one_mul]
    ac_rfl
  rw [e]
  refine Dg.of_sum _ (fun i => Nat.lt_of_le_of_lt (h1 i) (Nat.pow_lt_pow_right (by decide) (by unfold Pb7 W; decide))) (fun i hi => ite_eq_right (by omega))

theorem VecS.congrF {p m : Nat} {L : List Nat} {V : Nat → Nat → Nat} {B : Mch} {top : Nat → Nat → Nat} {fl fl' : Nat → Fr} {k e : Nat}
    (h : VecP p m L V (HC7 B top fl k) e) (hf : FEq k fl fl') : VecP p m L V (HC7 B top fl' k) e := by
  rwa [← HC7_congr B top fl fl' k hf]

end Chess.R7.Ep
