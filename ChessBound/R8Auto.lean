import ChessBound.R8File
/-!
# The automaton of the patterns with the bit of the rank of `D`'s king

Inner state `2 s + b`: inner state `s` of the automaton, bit `b`. Outer states in the same way.
-/

namespace Chess.R7.V
open Count R5 R6 DC

/-- The next state moved by `k`. -/
def shT (k : Nat) : Tm → Tm
  | .em e j => .em e (k + j) | .of o w j => .of o w (k + j) | .pn e j => .pn e (k + j) | .wp e j => .wp e (k + j)
  | .kd j => .kd (k + j) | .km j => .km (k + j)

theorem shT_j (k : Nat) (tm : Tm) : (shT k tm).j = k + tm.j := by cases tm <;> rfl
theorem shT_val (k : Nat) (tm : Tm) (p : Km) (A B X : Nat → Nat) (i : Nat) : (shT k tm).val p A B X i = tm.val p A B X i := by cases tm <;> rfl

def rowA (A : Au) (s r : Nat) : Nat := (A.cd.getD s []).getD r 0

def fileQV (E : Nat → Nat → Nat) (V : Nat → Nat → Fl → Fl → Nat) (DK F R df dr f : Nat) (A : Au) : Fr :=
  { kg := decide (f = F)
    cs := (List.range 8).map fun r => ⟨kmP F R f r, (List.range (2 * A.cd.length)).map fun s =>
      (cellC E V DK F R df dr (rowA A (s / 2) r) f r (s % 2)).map (shT (2 * (s / 2)))⟩
    inn := (List.range (2 * A.inn.length)).map fun j => (A.inn.getD (j / 2) []).flatMap fun s =>
      (innL DK df dr (rowA A s dr) f (j % 2)).map (2 * s + ·)
    out := (List.range (2 * A.cd.length)).map fun s =>
      match A.out.getD (s / 2) none, outL DK df dr (rowA A (s / 2) dr) f (s % 2) with | some y, some b => some (2 * y + b) | _, _ => none
    mx := (List.range (2 * A.mx.length)).map fun j => (A.mx.getD (j / 2) []).map fun y => (y.1, 2 * y.2 + j % 2) }

/-! ## Targets of the cells -/

section
variable {E : Nat → Nat → Nat} {V : Nat → Nat → Fl → Fl → Nat} {DK F R df dr : Nat}

theorem mnT_lt {e f r j k : Nat} {W : Fl → Nat} (hj : j < k) : ∀ tm ∈ mnT F R df dr e f r W j, tm.j < k := by
  intro tm h
  unfold mnT at h
  repeat' split at h
  all_goals simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  all_goals first
    | exact h.elim
    | (rcases h with h | h | h <;> subst h <;> exact hj)
    | (rcases h with h | h <;> subst h <;> exact hj)
    | (subst h; exact hj)

theorem emC_lt {c e f r j k : Nat} (hj : j < k) : ∀ tm ∈ emC c F R df dr e f r j, tm.j < k := by
  intro tm h
  unfold emC empT at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (rw [List.mem_singleton] at h; subst h; exact hj)

theorem mnC_lt {c e f r j k : Nat} {d : Fl} (hj : j < k) : ∀ tm ∈ mnC c V F R df dr e f r d j, tm.j < k := by
  intro tm h
  unfold mnC at h
  split at h
  · exact mnT_lt hj tm h
  · split at h
    · cases h
    · rw [List.mem_singleton] at h; subst h; exact hj
  · split at h
    · cases h
    · split at h
      · split at h <;> (rw [List.mem_singleton] at h; subst h; exact hj)
      · cases h
  · cases h

theorem kpV_bit {f r : Nat} : (∀ b nx, kpV DK df dr f r = .rt b nx → b = 1) ∧ (∀ b nx, kpV DK df dr f r = .lt b nx → b = 1) := by
  unfold kpV
  by_cases h : f = df
  · rw [ite_eq_left h]
    unfold kdP
    rw [ite_eq_left h]
    constructor <;> intro b nx hh
    all_goals
      repeat' split at hh
      all_goals first | (cases hh; done) | (cases hh; rfl)
  · rw [ite_eq_right h]
    constructor <;> intro b nx hh
    all_goals
      repeat' split at hh
      all_goals first | (cases hh; done) | (cases hh; rfl)

theorem cellC_lt {c f r j : Nat} (hj : j < 2) : ∀ tm ∈ cellC E V DK F R df dr c f r j, tm.j < 2 := by
  intro tm h
  have hb := kpV_bit (DK := DK) (df := df) (dr := dr) (f := f) (r := r)
  unfold cellC at h
  dsimp only at h
  cases hp : kpV DK df dr f r with
  | no =>
    rw [hp] at h; dsimp only at h
    rcases List.mem_append.1 h with h | h
    · exact emC_lt hj tm h
    · exact mnC_lt hj tm h
  | rt b nx =>
    rw [hp] at h; dsimp only at h
    split at h
    · rcases List.mem_append.1 h with h | h
      · refine emC_lt ?_ tm h; split <;> omega
      · exact mnC_lt (by omega) tm h
    · rcases List.mem_append.1 h with h | h
      · exact emC_lt hj tm h
      · exact mnC_lt hj tm h
  | lt b nx =>
    rw [hp] at h; dsimp only at h
    have hb1 := hb.2 b nx hp
    subst hb1
    have h01 : ∀ j < 2, bitB j 1 = false → j + 1 < 2 := by decide
    split at h
    · split at h
      · exact emC_lt hj tm h
      · cases h
    · rename_i h1
      have h1 : j + 1 < 2 := h01 j hj (by simpa using h1)
      rcases List.mem_append.1 h with h | h
      · rcases List.mem_append.1 h with h | h
        · rcases List.mem_append.1 h with h | h
          · exact emC_lt hj tm h
          · split at h
            · cases h
            · exact emC_lt h1 tm h
        · exact mnC_lt hj tm h
      · exact mnC_lt h1 tm h
  | kd =>
    rw [hp] at h; dsimp only at h
    by_cases h0 : j = (if 1 ≤ dr then 1 else 0)
    · rw [ite_eq_left h0] at h
      refine mnC_lt ?_ tm h; split <;> decide
    · rw [ite_eq_right h0] at h; cases h
end

/-! ## One inner state of the automaton -/

theorem vc7_emb {α : Type} (k : Nat) (c c' : α → Cl) (hp : ∀ a, (c a).p = (c' a).p) (ht : ∀ a, ∀ j < 2, (c a).tm (k + j) = ((c' a).tm j).map (shT k))
    (hl : ∀ a, ∀ j < 2, ∀ tm ∈ (c' a).tm j, tm.j < 2) {Φ Φ' : List Bool → Fn} (hΦ : ∀ w, ∀ j < 2, Φ w (k + j) = Φ' w j) (l : List α) (w : List Bool)
    {j : Nat} (hj : j < 2) : vc7 Φ (l.map c) w (k + j) = vc7 Φ' (l.map c') w j := by
  induction l generalizing w j with
  | nil => exact hΦ w j hj
  | cons a l ih =>
    simp only [List.map_cons, vc7]
    funext i
    unfold dCl
    rw [ht a j hj, S_map]
    apply S_congr; intro tm htm
    have hlt := hl a j hj tm htm
    rw [shT_val, shT_j, hp a, ih w hlt, ih (w ++ [true]) hlt]
    congr 1
    funext i
    dsimp only
    rw [ih (w ++ [true]) hlt, ih (w ++ [false]) hlt]

section
variable (E : Nat → Nat → Nat) (V : Nat → Nat → Fl → Fl → Nat) (DK F R df dr : Nat)

/-- The part of one inner state in a file. -/
def fst7 (f : Fr) (Φ : List Bool → Fn) (s i : Nat) : Nat :=
  if f.kg then dOut (vc7 (fun w s => dIn (f.o (Φ w) s)) f.cs [] s) i else vc7 (fun w => f.o (Φ w)) f.cs [] s i

theorem fv7_eq (f : Fr) (Φ : List Bool → Fn) (j i : Nat) : fv7 f Φ j i = S (f.inn.getD j []) fun s => fst7 f Φ s i := rfl

/-- The values behind the file for the inner state `s` of the automaton. -/
def Fb (A : Au) (j0 : Nat) (Φ : List Bool → Fn) : List Bool → Fn := fun w b i => S (mixL A.mx j0) fun y => y.1 * Φ w (2 * y.2 + b) i

theorem fst7_emb (f : Nat) (A : Au) (C : Nat → Nat → Nat) (Φ : List Bool → Fn) {s j0 : Nat} (hs : s < A.cd.length) (ho : A.out.getD s none = some j0)
    (hC : ∀ r, C f r = rowA A s r) {b : Nat} (hb : b < 2) (i : Nat) :
    fst7 (fileQV E V DK F R df dr f A) Φ (2 * s + b) i = fst7 (fileL E V DK F R df dr C f) (Fb A j0 Φ) b i := by
  have e2 : ∀ b < 2, (2 * s + b) / 2 = s ∧ (2 * s + b) % 2 = b ∧ 2 * s + b < 2 * A.cd.length := by intro b hb; omega
  have hoo : ∀ w, ∀ b < 2, (fileQV E V DK F R df dr f A).o (Φ w) (2 * s + b) = (fileL E V DK F R df dr C f).o (Fb A j0 Φ w) b := by
    intro w b hb
    obtain ⟨a1, a2, a3⟩ := e2 b hb
    funext i
    unfold Fr.o
    have g1 : (fileQV E V DK F R df dr f A).out.getD (2 * s + b) none = match A.out.getD s none, outL DK df dr (rowA A s dr) f b with
        | some y, some b => some (2 * y + b) | _, _ => none := by
      show ((List.range (2 * A.cd.length)).map _).getD _ none = _
      rw [getD_rangeN _ _ _ a3, a1, a2]
    have g2 : (fileL E V DK F R df dr C f).out.getD b none = outL DK df dr (rowA A s dr) f b := by
      show ((List.range 2).map _).getD _ none = _
      rw [getD_rangeN _ _ _ hb, hC]
    rw [g1, g2, ho]
    cases hq : outL DK df dr (rowA A s dr) f b with
    | none => rfl
    | some b' =>
      have hb' : b' < 2 := by
        unfold outL at hq
        split at hq
        · split at hq
          · cases hq; cases lnX DK df dr true 1 1 <;> decide
          · cases hq
        · split at hq
          · cases hq
          · cases hq; exact hb
      show mixF (fileQV E V DK F R df dr f A).mx (Φ w) (2 * j0 + b') i = Fb A j0 Φ w b' i
      rw [mixF_L]
      unfold Fb
      show S (mixL ((List.range (2 * A.mx.length)).map fun j => (A.mx.getD (j / 2) []).map fun y => (y.1, 2 * y.2 + j % 2)) (2 * j0 + b')) _ = _
      cases hm : A.mx with
      | nil => simp [mixL, S_cons, S_nil]
      | cons m ms =>
        have q0 : (List.range (2 * (m :: ms).length)).map (fun j => ((m :: ms).getD (j / 2) []).map fun y => (y.1, 2 * y.2 + j % 2)) ≠ [] := by
          intro h
          have := congrArg List.length h
          simp at this
        have q1 : ∀ (M : List (List (Nat × Nat))) j, M ≠ [] → mixL M j = M.getD j [] := by
          intro M j hM; cases M with
          | nil => exact (hM rfl).elim
          | cons a M => rfl
        rw [q1 _ _ q0, q1 (m :: ms) _ (by simp)]
        rcases Nat.lt_or_ge j0 (m :: ms).length with h | h
        · rw [getD_rangeN _ _ _ (by omega), show (2 * j0 + b') / 2 = j0 by omega, show (2 * j0 + b') % 2 = b' by omega, S_map]
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [List.length_map, List.length_range]; omega), List.getD_eq_getElem?_getD,
            List.getElem?_eq_none h]; rfl
  have hcs := fun (Ψ Ψ' : List Bool → Fn) (hΨ : ∀ w, ∀ j < 2, Ψ w (2 * s + j) = Ψ' w j) =>
    vc7_emb (2 * s) (fun r => (⟨kmP F R f r, (List.range (2 * A.cd.length)).map fun s =>
        (cellC E V DK F R df dr (rowA A (s / 2) r) f r (s % 2)).map (shT (2 * (s / 2)))⟩ : Cl))
      (fun r => ⟨kmP F R f r, (List.range 2).map (cellC E V DK F R df dr (C f r) f r)⟩) (fun _ => rfl)
      (fun r j hj => by
        obtain ⟨a1, a2, a3⟩ := e2 j hj
        show ((List.range (2 * A.cd.length)).map _).getD _ [] = (((List.range 2).map _).getD _ []).map _
        rw [getD_rangeN _ _ _ a3, getD_rangeN _ _ _ hj, a1, a2, hC])
      (fun r j hj tm h => by
        have h : tm ∈ ((List.range 2).map (cellC E V DK F R df dr (C f r) f r)).getD j [] := h
        rw [getD_rangeN _ _ _ hj] at h; exact cellC_lt hj tm h) hΨ (List.range 8) [] hb
  unfold fst7
  show (if decide (f = F) = true then _ else _) = if decide (f = F) = true then _ else _
  split
  · refine congrArg (fun g => dOut g i) ?_
    exact hcs _ _ fun w j hj => by show dIn _ = dIn _; rw [hoo w j hj]
  · exact congrFun (hcs _ _ fun w j hj => hoo w j hj) i

/-- The value of a file of the automaton is at least the sum over the inner states of the automaton. -/
theorem fv7_stateV (f : Nat) (A : Au) (Φ : List Bool → Fn) (j i : Nat) {b : Nat} (hb : b < 2) :
    S (A.inn.getD j []) (fun s => match A.cd[s]?, A.out.getD s none with
      | some _, some j0 => fv7 (fileL E V DK F R df dr (fun _ r => rowA A s r) f) (Fb A j0 Φ) b i
      | _, _ => 0) ≤ fv7 (fileQV E V DK F R df dr f A) Φ (2 * j + b) i := by
  rw [fv7_eq]
  have hi : (fileQV E V DK F R df dr f A).inn.getD (2 * j + b) [] = (A.inn.getD j []).flatMap fun s => (innL DK df dr (rowA A s dr) f b).map (2 * s + ·) := by
    show ((List.range (2 * A.inn.length)).map _).getD _ [] = _
    rcases Nat.lt_or_ge j A.inn.length with h | h
    · rw [getD_rangeN _ _ _ (by omega), show (2 * j + b) / 2 = j by omega, show (2 * j + b) % 2 = b by omega]
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [List.length_map, List.length_range]; omega), List.getD_eq_getElem?_getD,
        List.getElem?_eq_none h]; rfl
  rw [hi, S_flatMap]
  refine S_mono fun s _ => ?_
  cases hs : A.cd[s]? with
  | none => exact Nat.zero_le _
  | some c =>
    cases ho : A.out.getD s none with
    | none => exact Nat.zero_le _
    | some j0 =>
      dsimp only
      have hlt : s < A.cd.length := by
        rcases Nat.lt_or_ge s A.cd.length with h | h
        · exact h
        · rw [List.getElem?_eq_none h] at hs; cases hs
      rw [fv7_eq, S_map]
      have g : (fileL E V DK F R df dr (fun _ r => rowA A s r) f).inn.getD b [] = innL DK df dr (rowA A s dr) f b := by
        show ((List.range 2).map _).getD _ [] = _
        rw [getD_rangeN _ _ _ hb]
      rw [g]
      refine Nat.le_of_eq (S_congr fun t ht => ?_)
      have ht : t < 2 := by
        unfold innL at ht
        split at ht
        · split at ht
          · rw [List.mem_singleton] at ht; omega
          · cases ht
        · split at ht
          · cases ht
          · rw [List.mem_singleton] at ht; omega
      exact (fst7_emb E V DK F R df dr f A _ Φ hlt ho (fun _ => rfl) ht i).symm

/-- Only the values for the two states count. -/
theorem fv7_monoL {C : Nat → Nat → Nat} {f : Nat} {Φ Φ' : List Bool → Fn} (h : ∀ w, ∀ j < 2, ∀ i, Φ w j i ≤ Φ' w j i) (j i : Nat) :
    fv7 (fileL E V DK F R df dr C f) Φ j i ≤ fv7 (fileL E V DK F R df dr C f) Φ' j i := by
  have hv : ∀ (Ψ Ψ' : List Bool → Fn) (cs : List Cl), (∀ w j i, Ψ w j i ≤ Ψ' w j i) → ∀ w j i, vc7 Ψ cs w j i ≤ vc7 Ψ' cs w j i := by
    intro Ψ Ψ' cs hh
    induction cs with
    | nil => exact hh
    | cons c cs ih => exact fun w j i => dCl_mono c (ih w) (fun _ j i => Nat.add_le_add (ih _ j i) (ih _ j i)) (fun _ => ih _) j i
  have ho : ∀ w s i, (fileL E V DK F R df dr C f).o (Φ w) s i ≤ (fileL E V DK F R df dr C f).o (Φ' w) s i := by
    intro w s i
    refine Fr.o_mono _ (fun s j hj i => h w j ?_ i) s i
    obtain ⟨j0, h1, h2⟩ := hj
    have h2 : j = j0 := by simpa [mixS, fileL] using h2
    subst h2
    have h1 : ((List.range 2).map (outL DK df dr (C f dr) f)).getD s none = some j := h1
    rcases Nat.lt_or_ge s 2 with hs | hs
    · rw [getD_rangeN _ _ _ hs] at h1
      unfold outL at h1
      split at h1
      · split at h1
        · cases h1; cases lnX DK df dr true 1 1 <;> decide
        · cases h1
      · split at h1
        · cases h1
        · cases h1; exact hs
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [List.length_map, List.length_range]; exact hs)] at h1; cases h1
  refine S_mono fun s _ => ?_
  split
  · exact dOut_mono (fun i => hv _ _ _ (fun w s i => dIn_mono (fun i => ho w s i) i) _ _ _) i
  · exact hv _ _ _ (fun w s i => ho w s i) _ _ _

/-- The files of one pattern: `q` are the forced contents of the last `k` files. -/
def fileCV (k : Nat) (q : List (List Nat)) (f : Nat) : Fr := fileL E V DK F R df dr (fun f r => (q.getD (f + k - 8) []).getD r 0) f

/-- The value of an automaton is at least the sum over its runs. -/
theorem VF7_runsV (H : PS → Nat → Nat) (au : Nat → Au) (k : Nat) (hk : k ≤ 8) (π : PS) (j i : Nat) {b : Nat} (hb : b < 2) :
    S (runs au k j) (fun z => z.1 * VF7 H (fileCV E V DK F R df dr k z.2) k π b i) ≤ VF7 H (fun f => fileQV E V DK F R df dr f (au f)) k π (2 * j + b) i := by
  induction k generalizing π j i b with
  | zero => simp [runs, VF7]
  | succ k ih =>
    simp only [VF7]
    refine Nat.le_trans ?_ (fv7_stateV E V DK F R df dr (7 - k) (au (7 - k)) _ j i hb)
    simp only [runs]
    rw [S_flatMap]
    refine S_mono fun s _ => ?_
    cases hs : (au (7 - k)).cd[s]? with
    | none => simp [S_nil]
    | some c =>
      cases ho : (au (7 - k)).out.getD s none with
      | none => simp [S_nil]
      | some j0 =>
        dsimp only
        have hcd : ∀ r, rowA (au (7 - k)) s r = c.getD r 0 := by
          intro r; unfold rowA; rw [show (au (7 - k)).cd.getD s [] = c by rw [List.getD_eq_getElem?_getD, hs]; rfl]
        have e1 : ∀ z' : List (List Nat), fileCV E V DK F R df dr (k + 1) (c :: z') (7 - k) = fileL E V DK F R df dr (fun _ r => rowA (au (7 - k)) s r) (7 - k) := by
          intro z'
          unfold fileCV fileL
          simp only [show 7 - k + (k + 1) - 8 = 0 by omega, List.getD_cons_zero, hcd]
        have e2 : ∀ z' : List (List Nat), VF7 H (fileCV E V DK F R df dr (k + 1) (c :: z')) k = VF7 H (fileCV E V DK F R df dr k z') k := by
          intro z'
          apply VF7_congr; intro d hd
          unfold fileCV fileL
          simp only [show 7 - d + (k + 1) - 8 = (7 - d + k - 8) + 1 by omega, List.getD_cons_succ]
        refine Nat.le_trans (Nat.le_of_eq ?_) (fv7_monoL E V DK F R df dr (Φ := fun w b i =>
          S ((mixL (au (7 - k)).mx j0).flatMap fun y => (runs au k y.2).map fun z => (y.1 * z.1, c :: z.2))
            fun z => z.1 * VF7 H (fileCV E V DK F R df dr k z.2.tail) k (act (7 - k) π w) b i) ?_ b i)
        · rw [← S_fv7 _ _ (fun (z : Nat × List (List Nat)) w b i => z.1 * VF7 H (fileCV E V DK F R df dr k z.2.tail) k (act (7 - k) π w) b i)]
          apply S_congr; intro z hz
          obtain ⟨y, _, hz⟩ := List.mem_flatMap.1 hz
          obtain ⟨z', _, rfl⟩ := List.mem_map.1 hz
          dsimp only [List.tail_cons]
          rw [fv7_smul (y.1 * z'.1), e1, e2]
        · intro w b hb i
          rw [S_flatMap]
          unfold Fb
          refine S_mono fun y _ => ?_
          rw [S_map]
          simp only [List.tail_cons, Nat.mul_assoc]
          rw [S_mul_left]
          exact Nat.mul_le_mul_left _ (ih (by omega) _ _ _ hb)

theorem fileL_code (K : Sq) (q : DC.Pat) (hdr : dr < 8) {f : Nat} (hf : f < 8) :
    fileL E V DK F R df dr (codeQ K q) f = fileCV E V DK F R df dr 8 (rowsQ K q) f := by
  unfold fileCV
  have : ∀ r < 8, ((rowsQ K q).getD (f + 8 - 8) []).getD r 0 = codeQ K q f r := by
    intro r hr
    unfold rowsQ
    rw [Nat.add_sub_cancel, getD_range_map _ _ hf, getD_rangeN _ _ _ hr]
  unfold fileL
  dsimp only
  rw [this dr hdr]
  simp only [Fr.mk.injEq, true_and, and_true]
  apply List.map_congr_left; intro r hr
  rw [this r (List.mem_range.1 hr)]

end

/-- The automaton with the first states `J` contains the patterns. -/
def AuJ (DK df dr : Nat) (J : List Nat) (au : Nat → Au) : Prop :=
  covB ((pats DK (qs df dr)).map fun q => (rT q.ty, rowsQ (qs df dr) q)) (J.flatMap fun j => runs au 8 j) = true

theorem auto_geV (E : Nat → Nat → Nat) (V : Nat → Nat → Fl → Fl → Nat) {DK F R df dr : Nat} {J : List Nat} {au : Nat → Au} (h : AuJ DK df dr J au) (hdr : dr < 8)
    (H : PS → Nat → Nat) (s : Nat) :
    S (pats DK (qs df dr)) (fun q => rT q.ty * VF7 H (fileL E V DK F R df dr (codeQ (qs df dr) q)) 8 ⟨0, 0, 0, 0⟩ 0 s) ≤
      S J fun j => VF7 H (fun f => fileQV E V DK F R df dr f (au f)) 8 ⟨0, 0, 0, 0⟩ (2 * j) s := by
  refine Nat.le_trans ?_ (S_mono fun j _ => VF7_runsV E V DK F R df dr H au 8 (Nat.le_refl _) ⟨0, 0, 0, 0⟩ j s (b := 0) (by decide))
  rw [← S_flatMap (fun j => runs au 8 j) J fun z => z.1 * VF7 H (fileCV E V DK F R df dr 8 z.2) 8 ⟨0, 0, 0, 0⟩ 0 s]
  refine Nat.le_trans (Nat.le_of_eq ?_) (covB_ok h fun c => VF7 H (fileCV E V DK F R df dr 8 c) 8 ⟨0, 0, 0, 0⟩ 0 s)
  rw [S_map]
  apply S_congr; intro q _
  dsimp only
  rw [VF7_congr H _ (fileCV E V DK F R df dr 8 (rowsQ (qs df dr) q)) 8 fun d hd => fileL_code E V DK F R df dr _ _ hdr (by omega)]

/-- The run of the automaton. -/
theorem RunP.ofQV {DK F R df dr : Nat} {E : Nat → Nat → Nat} {V : Nat → Nat → Fl → Fl → Nat} (hV : WOK V) (hdr : dr < 8) (hDK : 1 ≤ DK) {J : List Nat}
    {au : Nat → Au} (hA : AuJ DK df dr J au) {H : PS → Nat → Nat} {X : Nat}
    (hX : S J (fun j => S (List.range 8) fun s => VF7 H (fun f => fileQV E V DK F R df dr f (au f)) 8 ⟨0, 0, 0, 0⟩ (2 * j) s) ≤ X) :
    RunP DK F R df dr (fun q u => gAC E V (codeQ (qs df dr) q) u DK F R df dr) H X := fun Q g h => by
  refine Nat.le_trans (S_mono fun q _ => Nat.mul_le_mul_left _ (shapesC hV (codeQ (qs df dr) q) DK F R df dr hdr hDK
    H (Q q) (g q) fun l h1 h2 => h q l h1 h2)) (Nat.le_trans ?_ hX)
  simp only [← S_mul_left]
  rw [S_comm, S_comm (l := J)]
  exact S_mono fun s _ => auto_geV E V hA hdr H s

/-- No forced contents. -/
theorem RunP.ofL {DK F R df dr : Nat} {E : Nat → Nat → Nat} {V : Nat → Nat → Fl → Fl → Nat} (hV : WOK V) (hdr : dr < 8) (hDK : 1 ≤ DK)
    {H : PS → Nat → Nat} {ρ Y : Nat} (hρ : S (pats DK (qs df dr)) (fun q => rT q.ty) ≤ ρ)
    (hY : S (List.range 8) (fun s => VF7 H (fileL E V DK F R df dr fun _ _ => 0) 8 ⟨0, 0, 0, 0⟩ 0 s) ≤ Y) :
    RunP DK F R df dr (fun _ u => gAC E V (fun _ _ => 0) u DK F R df dr) H (ρ * Y) := fun Q g h => by
  refine Nat.le_trans (S_mono fun q _ => Nat.mul_le_mul_left _ (Nat.le_trans (shapesC hV (fun _ _ => 0) DK F R df dr hdr hDK
    H (Q q) (g q) fun l h1 h2 => by
      obtain ⟨u, a, b, _, c⟩ := h q l h1 h2
      exact ⟨u, a, b, fun _ _ _ _ => trivial, c⟩) hY)) ?_
  rw [S_mul_right]
  exact Nat.mul_le_mul_right _ hρ

end Chess.R7.V
