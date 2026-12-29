import ChessBound.E7Pos
import ChessBound.E7Fac
import ChessBound.R7PairB
/-!
# Pairs of kings for the positions with an en passant target, and the final count
-/

set_option maxRecDepth 100000

namespace Chess.R7.Ep
open Count R5 R6 DC

/-! ## Pairs of kings -/

theorem div_add (a b D : Nat) : a / D + b / D ≤ (a + b) / D := by
  rcases Nat.eq_zero_or_pos D with h | h
  · subst h; simp
  · rw [Nat.le_div_iff_mul_le h, Nat.add_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self a D) (Nat.div_mul_le_self b D)

theorem S_div_le {α : Type} (l : List α) (f : α → Nat) (D : Nat) : S l (fun x => f x / D) ≤ S l f / D := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons a l ih => rw [S_cons, S_cons]; exact Nat.le_trans (Nat.add_le_add_left ih _) (div_add _ _ _)

/-- The value of a run for all patterns, exact. -/
def RunE (F R df dr : Nat) (val : Of → Nat) (E : Nat → Nat → Nat) (K : Nat) (H : PS → Nat → Nat) (X : Nat) : Prop :=
  S (List.range 7) (fun P => S (List.range 8) fun s => VFE H (file1E F R df dr E (WV val E K df dr) (codeE P)) 8 ⟨0, 0, 0, 0⟩ 0 s) ≤ X

theorem EwB_pos (F R df dr : Nat) {e : Nat} (h : 0 < e) : 0 < EwB F R df dr e := PP_pos fun f r => by
  unfold eK7; split
  · decide
  · exact h

/-- A pair of kings, with the check of the numbers. -/
theorem E1_pair {F R df dr p q z E0 e K v : Nat} {L LB : List (List (List Nat))} {g : Nat} {c : Nat → Nat → Nat → Nat → Nat}
    {X YT YF U : Nat} (hT : TabN1 (ktyp F R) (ktyp df dr) (facL L g (ktyp df dr)) (facL LB g (ktyp df dr)) c)
    (r0 : RunE F R df dr (val0 (ktyp df dr)) (cellEN 1 df dr (ktyp df dr)) 1000 (Hv (hF (facL L g (ktyp df dr)) c K)) X)
    (rT : RunE F R df dr (valC (ktyp df dr) p q true) (fun _ _ => e) (1000 * (p * q)) (Hv (hF (surL L LB g (ktyp df dr)) c K)) YT)
    (rF : RunE F R df dr (valC (ktyp df dr) p q false) (fun _ _ => e) (1000 * (p * q)) (Hv (hF (surL L LB g (ktyp df dr)) c K)) YF)
    (rU : RunE F R df dr (valU (ktyp df dr) z) (fun _ _ => e) (1000 * z) (Hv (hF (facL LB g (ktyp df dr)) c K)) U)
    (hE0 : Nat.beq E0 (R5.PP (eK7 (cellEN 1 df dr (ktyp df dr)) F R df dr)) = true)
    (hs : (Nat.blt df 8 && Nat.blt dr 8 && Nat.ble 1 q && Nat.ble q p && Nat.ble 2 z && Nat.ble 1 e && Nat.ble 1 E0) = true)
    (hv : Nat.ble (32 * p * z * EwB F R df dr e * X + 32 * q * z * E0 * YT + 32 * q * z * E0 * YF + 6 * p * E0 * U)
      (v * (2 ^ 25 * 2 ^ K * p * z * E0 * EwB F R df dr e)) = true) : CardLE (PosE F R df dr) v := by
  simp only [Bool.and_eq_true] at hs
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hs
  have hE := EwB_pos F R df dr (Nat.le_of_ble_eq_true h6)
  have h3 := Nat.le_of_ble_eq_true h3; have h4 := Nat.le_of_ble_eq_true h4; have h5 := Nat.le_of_ble_eq_true h5
  have key := fun P => pairC (C := codeE P) (F := F) (R := R) (Nat.le_of_ble_eq_true h1) (Nat.le_of_ble_eq_true h2) hT h3 h4 h5 (K := K) (E0 := E0) (EB := EwB F R df dr e)
    (Nat.le_of_ble_eq_true h7) hE (by rw [Nat.eq_of_beq_eq_true hE0]; exact RB.of (val0_ok _) (cellEN 1 df dr (ktyp df dr)) (by decide : 0 < 1000) _)
    (RB.of (valC_ok _ p q true) (fun _ _ => e) (Nat.mul_pos (by decide) (Nat.mul_pos (Nat.lt_of_lt_of_le h3 h4) h3) : 0 < 1000 * (p * q)) _)
    (RB.of (valC_ok _ p q false) (fun _ _ => e) (Nat.mul_pos (by decide) (Nat.mul_pos (Nat.lt_of_lt_of_le h3 h4) h3) : 0 < 1000 * (p * q)) _)
    (RB.of (valU_ok _ z) (fun _ _ => e) (Nat.mul_pos (by decide) (by omega) : 0 < 1000 * z) _)
  refine (card_pats fun P _ => key P).mono (fun _ h => h) (Nat.le_trans (S_div_le _ _ _) (Nat.le_trans (Nat.div_le_div_right ?_) (div_ble hv)))
  simp only [S_add, S_mul_left]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ r0) (Nat.mul_le_mul_left _ rT)) (Nat.mul_le_mul_left _ rF)) (Nat.mul_le_mul_left _ rU)

theorem VFE_zero (fl : Nat → Fr) (k : Nat) (π : PS) (j i : Nat) : VFE (fun _ _ => 0) fl k π j i = 0 := by
  induction k generalizing π j i with
  | zero => rfl
  | succ k ih =>
    have e : (fun w => VFE (fun _ _ => 0) fl k (acE (7 - k) π w)) = fun w j i => 0 * VFE (fun _ _ => 0) fl k (acE (7 - k) π w) j i := by
      funext w j i; rw [ih, Nat.zero_mul]
    show fv7 (fl (7 - k)) (fun w => VFE (fun _ _ => 0) fl k (acE (7 - k) π w)) j i = 0
    rw [e, fv7_smul, Nat.zero_mul]

/-- The larger factor for all shapes, two runs. -/
theorem E1B_pair {F R df dr z E0 e K v : Nat} {LB : List (List (List Nat))} {g : Nat} {c : Nat → Nat → Nat → Nat → Nat}
    {X U : Nat} (hT : TabN1 (ktyp F R) (ktyp df dr) (facL LB g (ktyp df dr)) (facL LB g (ktyp df dr)) c)
    (r0 : RunE F R df dr (val0 (ktyp df dr)) (cellEN 1 df dr (ktyp df dr)) 1000 (Hv (hF (facL LB g (ktyp df dr)) c K)) X)
    (rU : RunE F R df dr (valU (ktyp df dr) z) (fun _ _ => e) (1000 * z) (Hv (hF (facL LB g (ktyp df dr)) c K)) U)
    (hE0 : Nat.beq E0 (R5.PP (eK7 (cellEN 1 df dr (ktyp df dr)) F R df dr)) = true)
    (hs : (Nat.blt df 8 && Nat.blt dr 8 && Nat.ble 2 z && Nat.ble 1 e && Nat.ble 1 E0) = true)
    (hv : Nat.ble (32 * z * EwB F R df dr e * X + 6 * E0 * U) (v * (2 ^ 25 * 2 ^ K * z * E0 * EwB F R df dr e)) = true) : CardLE (PosE F R df dr) v := by
  simp only [Bool.and_eq_true] at hs
  obtain ⟨⟨⟨⟨h1, h2⟩, h5⟩, h6⟩, h7⟩ := hs
  have h0 : ∀ X, RunE F R df dr (valC (ktyp df dr) 1 1 X) (fun _ _ => e) (1000 * (1 * 1)) (Hv (hF (surL LB LB g (ktyp df dr)) c K)) 0 := fun X => by
    unfold RunE
    rw [show surL LB LB g (ktyp df dr) = fun n => facL LB g (ktyp df dr) n - facL LB g (ktyp df dr) n from rfl, Hv_zero]
    simp only [VFE_zero, S_zero]; exact Nat.le_refl _
  exact E1_pair hT r0 (h0 true) (h0 false) rU hE0 (by simp only [Bool.and_eq_true]; exact ⟨⟨⟨⟨⟨⟨h1, h2⟩, rfl⟩, rfl⟩, h5⟩, h6⟩, h7⟩)
    (by simpa only [Nat.mul_one, Nat.mul_zero, Nat.add_zero] using hv)

theorem facL_all {g td : Nat} (hg : g < 3) (htd : td < 6) (n : Nat) : facL fE g td n ≤ facL fEB g td n := by
  rcases Nat.lt_or_ge n 28 with h | h
  · exact Nat.le_of_ble_eq_true (List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 fE_le g (List.mem_range.2 hg)) td (List.mem_range.2 htd)) n (List.mem_range.2 h))
  · rw [facL_big fE_len.1 g td n h]; exact Nat.zero_le _

theorem Tab1.big (h : Tab1 0 6 fE fEB c7I) : Tab1 0 6 fEB fEB c7I := fun tm h1 td h2 h3 => (h tm h1 td h2 h3).big (facL_all (grp6_lt tm) h3)

/-- What is proved for a square of `D`'s king, entry `i = 8 df + dr`. -/
def PaE (F R : Nat) (cs : List Nat) (i : Nat) : Prop := adjK F R (i / 8) (i % 8) = true ∨ CardLE (PosE F R (i / 8) (i % 8)) (cs.getD i 0)

theorem SqE.of {F R : Nat} {cs : List Nat} (h : ∀ i < 64, PaE F R cs i) : SqE F R cs := fun df h1 dr h2 => by
  have := h (8 * df + dr) (by omega)
  unfold PaE at this
  rwa [show (8 * df + dr) / 8 = df by omega, show (8 * df + dr) % 8 = dr by omega] at this

/-! ## The final count -/

/-- Bound for the positions with a target and a castling right. -/
def epR : Nat := 224424781247801500730165376068455479444234 + 224421959509127241044391214728266964017396

theorem epR_card : CardLE (fun p => Inv p ∧ p.castling ≠ ⟨false, false, false, false⟩ ∧ p.ep ≠ none) epR := by
  have hc : cases.all (fun k => decide (k.par.1 = none) == decide (k.ep = none)) = true := by decide +kernel
  have h1 : CardLE (fun p => ∃ k ∈ cases.filter fun k => restQ k.par && k.ep.isSome, k.Has p)
      (224424781247801500730165376068455479444234 + 224421959509127241044391214728266964017396) := by
    refine (CardLE.exists_mem _ (fun k => valS k.par) fun k hk => ?_).mono (fun _ h => h) ?_
    · have h2 := List.mem_filter.1 hk
      rw [Bool.and_eq_true] at h2
      exact valS_card k h2.1 h2.2.1
    · rw [S_filter]
      have h2 : S classes (fun x => x.1 * valE x.2) = 224424781247801500730165376068455479444234 + 224421959509127241044391214728266964017396 := by
        have e0 : S (classesOf (2, none)) (fun x => x.1 * valE x.2) = 0 := by decide +kernel
        have e1 : ∀ c : Color, S (classesOf (14, some c)) (fun x => x.1 * valE x.2) = S (classesOf (14, some c)) fun x => x.1 * valS x.2 := by
          intro c
          apply S_congr; intro x hx
          have h3 : ∀ c ∈ [Color.white, .black], ((classesOf (14, some c)).all fun x => decide (x.2.1 ≠ none)) = true := by decide +kernel
          have h4 := of_decide_eq_true (List.all_eq_true.1 (h3 c (by cases c <;> simp)) x hx)
          unfold valE; rw [ite_eq_right h4]
        unfold classes
        rw [S_append, S_append, e0, e1, e1, rest1, rest2, Nat.zero_add]
      rw [← h2, ← S_cases' valE]
      apply S_mono; intro k hk
      by_cases h3 : (restQ k.par && k.ep.isSome) = true
      · rw [ite_eq_left h3]
        have h4 := beq_iff_eq.1 (List.all_eq_true.1 hc k hk)
        rw [Bool.and_eq_true] at h3
        have h5 : k.ep ≠ none := fun h => by rw [h] at h3; cases h3.2
        have h6 : k.par.1 ≠ none := fun h => by rw [h] at h4; simp [h5] at h4
        unfold valE; rw [ite_eq_right h6]; exact Nat.le_refl _
      · rw [ite_eq_right h3]; exact Nat.zero_le _
  refine h1.mono (fun p hp => ?_) (Nat.le_refl _)
  rcases special_split hp.1 (.inr hp.2.2) with ⟨k, hk, hh⟩ | h
  · refine ⟨k, List.mem_filter.2 ⟨(List.mem_filter.1 hk).1, ?_⟩, hh⟩
    rw [Bool.and_eq_true]
    refine ⟨(List.mem_filter.1 hk).2, ?_⟩
    cases he : k.ep with
    | some x => rfl
    | none =>
      exfalso; apply hp.2.2
      rw [hh.2.2.1]; unfold Case.epSq; rw [he]; rfl
  · rcases h with h | h <;> exact absurd h.2.1 hp.2.1

/-- The number of reachable positions, en passant targets counted with the patterns. -/
theorem reachable_card7E {DK : Nat} {cs : Nat → Nat → List Nat} (h : ∀ F < 8, ∀ R < 8, SqN DK F R (cs F R)) {v : CV} (hv : CasOK v)
    {ce : Nat → Nat → List Nat} (he : ∀ F < 8, ∀ R < 8, SqE F R (ce F R))
    {N : Nat} (hN : 4 * total7 cs + (2 * castN v + (epR + 4 * totalE ce)) ≤ N) : ∃ f : {p : Position // Reachable p} → Fin N, Function.Injective f := by
  refine CardLE.fin (((plain_card7 h).or ((casP_card hv).or (epR_card.or (epN_card he)))).mono (fun p hp => ?_) hN)
  by_cases h2 : p.ep = none
  · by_cases h1 : p.castling = ⟨false, false, false, false⟩
    · exact .inl ⟨⟨h1, h2⟩, reachable_inv hp, reachable_near hp, reachable_kinv hp, reachable_S1_or_S2 DK hp⟩
    · exact .inr (.inl ⟨h1, h2, reachable_inv hp, reachable_near hp, reachable_kinv hp⟩)
  · by_cases h1 : p.castling = ⟨false, false, false, false⟩
    · exact .inr (.inr (.inr ⟨h1, h2, reachable_inv hp, reachable_near hp, reachable_kinv hp, reachable_S1_or_S2 1 hp⟩))
    · exact .inr (.inr (.inl ⟨reachable_inv hp, h1, h2⟩))

/-- The same as a bound for the positions with a right or a target, for `reachable_card7`. -/
theorem special_card7E {v : CV} (hv : CasOK v) {ce : Nat → Nat → List Nat} (he : ∀ F < 8, ∀ R < 8, SqE F R (ce F R)) :
    CardLE (fun p => Reachable p ∧ (p.castling ≠ ⟨false, false, false, false⟩ ∨ p.ep ≠ none)) (2 * castN v + (epR + 4 * totalE ce)) := by
  refine ((casP_card hv).or (epR_card.or (epN_card he))).mono (fun p hp => ?_) (Nat.le_refl _)
  obtain ⟨hp, h0⟩ := hp
  by_cases h2 : p.ep = none
  · exact .inl ⟨h0.resolve_right fun h => h h2, h2, reachable_inv hp, reachable_near hp, reachable_kinv hp⟩
  · by_cases h1 : p.castling = ⟨false, false, false, false⟩
    · exact .inr (.inr ⟨h1, h2, reachable_inv hp, reachable_near hp, reachable_kinv hp, reachable_S1_or_S2 1 hp⟩)
    · exact .inr (.inl ⟨reachable_inv hp, h1, h2⟩)

end Chess.R7.Ep
