import ChessBound.R8Auto
/-!
# Only the states that are reached

`prune T f`: the file `f` where the inner states outside of `T` have no state behind them. `prA`: the check that the lists `D` (states before a file) and `T`
(inner states) are closed; it does not depend on `M`'s king and on the weights.
-/

namespace Chess.R7.V
open Count R5 R6 DC

def prune (T : List Nat) (f : Fr) : Fr :=
  { kg := f.kg, cs := f.cs, inn := f.inn, out := (List.range f.out.length).map fun s => if T.contains s then f.out.getD s none else none, mx := f.mx }

theorem prune_out (T : List Nat) (f : Fr) (s : Nat) : (prune T f).out.getD s none = if T.contains s then f.out.getD s none else none := by
  unfold prune
  dsimp only
  rcases Nat.lt_or_ge s f.out.length with h | h
  · rw [getD_rangeN _ _ _ h]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [List.length_map, List.length_range]; exact h), List.getD_eq_getElem?_getD (l := f.out),
      List.getElem?_eq_none h]
    simp

/-- The lists are closed for the file `f`. -/
structure PrOK (D T D' : List Nat) (f : Fr) : Prop where
  inn : ∀ j ∈ D, ∀ s ∈ f.inn.getD j [], s ∈ T
  cs : ∀ c ∈ f.cs, ∀ s ∈ T, ∀ tm ∈ c.tm s, tm.j ∈ T
  out : ∀ s ∈ T, ∀ y, f.out.getD s none = some y → ∀ z ∈ mixL f.mx y, z.2 ∈ D'

theorem vc7_le {T : List Nat} (cs : List Cl) (hc : ∀ c ∈ cs, ∀ s ∈ T, ∀ tm ∈ c.tm s, tm.j ∈ T) {Φ Φ' : List Bool → Fn}
    (h : ∀ w, ∀ s ∈ T, ∀ i, Φ w s i ≤ Φ' w s i) (w : List Bool) : ∀ s ∈ T, ∀ i, vc7 Φ cs w s i ≤ vc7 Φ' cs w s i := by
  induction cs generalizing w with
  | nil => exact h w
  | cons c cs ih =>
    intro s hs i
    have ih := ih fun c hc' => hc c (List.mem_cons_of_mem _ hc')
    simp only [vc7]
    exact S_mono fun tm htm => by
      have hj := hc c List.mem_cons_self s hs tm htm
      exact tm.val_mono c.p (ih w _ hj) (fun _ i => Nat.add_le_add (ih _ _ hj i) (ih _ _ hj i)) (fun _ => ih _ _ hj) i

theorem fv7_prune {D T D' : List Nat} {f : Fr} (h : PrOK D T D' f) {Φ Φ' : List Bool → Fn} (hΦ : ∀ w, ∀ j ∈ D', ∀ i, Φ w j i ≤ Φ' w j i) :
    ∀ j ∈ D, ∀ i, fv7 f Φ j i ≤ fv7 (prune T f) Φ' j i := by
  intro j hj i
  have ho : ∀ w, ∀ s ∈ T, ∀ i, f.o (Φ w) s i ≤ (prune T f).o (Φ' w) s i := by
    intro w s hs i
    unfold Fr.o
    rw [prune_out, ite_eq_left (List.contains_iff_mem.2 hs)]
    cases hy : f.out.getD s none with
    | none => exact Nat.le_refl _
    | some y =>
      show mixF f.mx _ _ _ ≤ mixF f.mx _ _ _
      rw [mixF_L, mixF_L]
      exact S_mono fun z hz => Nat.mul_le_mul_left _ (hΦ w _ (h.out s hs y hy z hz) i)
  refine S_mono fun s hs => ?_
  have hs := h.inn j hj s hs
  show (if f.kg = true then _ else _) ≤ if f.kg = true then _ else _
  split
  · exact dOut_mono (fun i => vc7_le f.cs h.cs (fun w s hs i => dIn_mono (fun i => ho w s hs i) i) [] s hs i) i
  · exact vc7_le f.cs h.cs (fun w s hs i => ho w s hs i) [] s hs i

theorem VF7_prune (H : PS → Nat → Nat) {fl : Nat → Fr} {D T : Nat → List Nat} (h : ∀ d < 8, PrOK (D d) (T d) (D (d + 1)) (fl d)) (k : Nat) (hk : k ≤ 8) (π : PS) :
    ∀ j ∈ D (8 - k), ∀ i, VF7 H fl k π j i ≤ VF7 H (fun d => prune (T d) (fl d)) k π j i := by
  induction k generalizing π with
  | zero => intro j _ i; exact Nat.le_refl _
  | succ k ih =>
    rw [show 8 - (k + 1) = 7 - k by omega]
    refine fv7_prune (h (7 - k) (by omega)) fun w j hj i => ?_
    rw [show 7 - k + 1 = 8 - k by omega] at hj
    exact ih (by omega) _ j hj i

/-! ## The next states of a cell -/

def nxC (DK df dr c f r j : Nat) : List Nat :=
  let em := fun (j : Nat) => match c with | 1 => [] | 4 => [] | _ => [j]
  let mn := fun (j : Nat) => match c with | 0 => [j] | 1 => [j] | 4 => [j] | _ => []
  match kpV DK df dr f r with
  | .no => em j ++ mn j
  | .rt b nx => if bitB j b then em (if nx then j else j - b) ++ mn (j - b) else em j ++ mn j
  | .lt b nx => if bitB j b then (if nx then em j else []) else em j ++ (if nx then [] else em (j + b)) ++ mn j ++ mn (j + b)
  | .kd => if j = (if 1 ≤ dr then 1 else 0) then mn (if dr ≤ 6 then 1 else 0) else []

section
variable {E : Nat → Nat → Nat} {V : Nat → Nat → Fl → Fl → Nat} {DK F R df dr : Nat}

theorem emC_nx {c e f r j : Nat} : ∀ tm ∈ emC c F R df dr e f r j, tm.j ∈ (match c with | 1 => [] | 4 => [] | _ => [j] : List Nat) := by
  intro tm h
  unfold emC empT at h
  split at h
  · cases h
  · cases h
  · rename_i h1 h4
    split at h
    · cases h
    · rw [List.mem_singleton] at h; subst h
      split
      · exact (h1 rfl).elim
      · exact (h4 rfl).elim
      · exact List.mem_singleton.2 rfl

theorem mnT_j {e f r j : Nat} {W : Fl → Nat} : ∀ tm ∈ mnT F R df dr e f r W j, tm.j = j := by
  intro tm h
  unfold mnT at h
  repeat' split at h
  all_goals simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  all_goals first
    | exact h.elim
    | (rcases h with h | h | h <;> subst h <;> rfl)
    | (rcases h with h | h <;> subst h <;> rfl)
    | (subst h; rfl)

theorem mnC_nx {c e f r j : Nat} {d : Fl} : ∀ tm ∈ mnC c V F R df dr e f r d j, tm.j ∈ (match c with | 0 => [j] | 1 => [j] | 4 => [j] | _ => [] : List Nat) := by
  intro tm h
  unfold mnC at h
  split at h
  · exact List.mem_singleton.2 (mnT_j tm h)
  · split at h
    · cases h
    · rw [List.mem_singleton] at h; subst h; exact List.mem_singleton.2 rfl
  · split at h
    · cases h
    · split at h
      · split at h <;> (rw [List.mem_singleton] at h; subst h; exact List.mem_singleton.2 rfl)
      · cases h
  · cases h

theorem cellC_nx {c f r j : Nat} : ∀ tm ∈ cellC E V DK F R df dr c f r j, tm.j ∈ nxC DK df dr c f r j := by
  intro tm h
  unfold cellC at h
  unfold nxC
  dsimp only at h ⊢
  cases hp : kpV DK df dr f r with
  | no =>
    rw [hp] at h; dsimp only at h ⊢
    rcases List.mem_append.1 h with h | h
    · exact List.mem_append_left _ (emC_nx tm h)
    · exact List.mem_append_right _ (mnC_nx tm h)
  | rt b nx =>
    rw [hp] at h; dsimp only at h ⊢
    by_cases hb : bitB j b = true
    · rw [ite_eq_left hb] at h ⊢
      rcases List.mem_append.1 h with h | h
      · exact List.mem_append_left _ (emC_nx tm h)
      · exact List.mem_append_right _ (mnC_nx tm h)
    · rw [ite_eq_right hb] at h ⊢
      rcases List.mem_append.1 h with h | h
      · exact List.mem_append_left _ (emC_nx tm h)
      · exact List.mem_append_right _ (mnC_nx tm h)
  | lt b nx =>
    rw [hp] at h; dsimp only at h ⊢
    by_cases hb : bitB j b = true
    · rw [ite_eq_left hb] at h ⊢
      cases nx with
      | true => exact emC_nx tm h
      | false => cases h
    · rw [ite_eq_right hb] at h ⊢
      rcases List.mem_append.1 h with h | h
      · refine List.mem_append_left _ ?_
        rcases List.mem_append.1 h with h | h
        · refine List.mem_append_left _ ?_
          rcases List.mem_append.1 h with h | h
          · exact List.mem_append_left _ (emC_nx tm h)
          · cases nx with
            | true => cases h
            | false => exact List.mem_append_right _ (emC_nx tm h)
        · exact List.mem_append_right _ (mnC_nx tm h)
      · exact List.mem_append_right _ (mnC_nx tm h)
  | kd =>
    rw [hp] at h; dsimp only at h ⊢
    by_cases h0 : j = (if 1 ≤ dr then 1 else 0)
    · rw [ite_eq_left h0] at h ⊢; exact mnC_nx tm h
    · rw [ite_eq_right h0] at h; cases h
end

/-! ## The check for the automaton -/

/-- One file: `D` before it, `T` inside, `D'` behind it. -/
def prF (DK df dr f : Nat) (A : Au) (D T D' : List Nat) : Bool :=
  let g := fileQV (fun _ _ => 0) (fun _ _ _ _ => 0) DK 100 100 df dr f A
  (D.all fun j => (g.inn.getD j []).all fun s => T.contains s) &&
  (T.all fun s => Nat.blt s (2 * A.cd.length) && (List.range 8).all fun r => (nxC DK df dr (rowA A (s / 2) r) f r (s % 2)).all fun j => T.contains (2 * (s / 2) + j)) &&
  T.all fun s => match g.out.getD s none with | none => true | some y => (mixL g.mx y).all fun z => D'.contains z.2

theorem PrOK.of {E : Nat → Nat → Nat} {V : Nat → Nat → Fl → Fl → Nat} {DK F R df dr f : Nat} {A : Au} {D T D' : List Nat} (h : prF DK df dr f A D T D' = true) :
    PrOK D T D' (fileQV E V DK F R df dr f A) := by
  unfold prF at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨fun j hj s hs => ?_, fun c hc s hs tm htm => ?_, fun s hs y hy z hz => ?_⟩
  · exact List.contains_iff_mem.1 (List.all_eq_true.1 (List.all_eq_true.1 h1 j hj) s hs)
  · have hs' := List.all_eq_true.1 h2 s hs
    rw [Bool.and_eq_true] at hs'
    have hlt := Nat.le_of_ble_eq_true hs'.1
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hc
    have htm : tm ∈ ((List.range (2 * A.cd.length)).map fun s => (cellC E V DK F R df dr (rowA A (s / 2) r) f r (s % 2)).map (shT (2 * (s / 2)))).getD s [] := htm
    rw [getD_rangeN _ _ _ hlt] at htm
    obtain ⟨tm', h4, rfl⟩ := List.mem_map.1 htm
    rw [shT_j]
    exact List.contains_iff_mem.1 (List.all_eq_true.1 (List.all_eq_true.1 hs'.2 r hr) _ (cellC_nx tm' h4))
  · have := List.all_eq_true.1 h3 s hs
    have hy : (fileQV (fun _ _ => 0) (fun _ _ _ _ => 0) DK 100 100 df dr f A).out.getD s none = some y := hy
    rw [hy] at this
    exact List.contains_iff_mem.1 (List.all_eq_true.1 this z hz)

/-- All files. -/
def prA (DK df dr : Nat) (J : List Nat) (au : Nat → Au) (D T : List (List Nat)) : Bool :=
  (J.all fun j => (D.getD 0 []).contains (2 * j)) && (List.range 8).all fun d => prF DK df dr d (au d) (D.getD d []) (T.getD d []) (D.getD (d + 1) [])

/-- File `f` of the automaton, with the reached states only. -/
def fileQP (E : Nat → Nat → Nat) (V : Nat → Nat → Fl → Fl → Nat) (DK F R df dr f : Nat) (A : Au) (T : List Nat) : Fr := prune T (fileQV E V DK F R df dr f A)

/-- The run of the automaton. -/
theorem RunP.ofQP {DK F R df dr : Nat} {E : Nat → Nat → Nat} {V : Nat → Nat → Fl → Fl → Nat} (hV : WOK V) (hdr : dr < 8) (hDK : 1 ≤ DK) {J : List Nat}
    {au : Nat → Au} (hA : AuJ DK df dr J au) {D T : List (List Nat)} (hP : prA DK df dr J au D T = true) {H : PS → Nat → Nat} {X : Nat}
    (hX : S J (fun j => S (List.range 8) fun s => VF7 H (fun f => fileQP E V DK F R df dr f (au f) (T.getD f [])) 8 ⟨0, 0, 0, 0⟩ (2 * j) s) ≤ X) :
    RunP DK F R df dr (fun q u => gAC E V (codeQ (qs df dr) q) u DK F R df dr) H X := by
  refine RunP.ofQV hV hdr hDK hA (Nat.le_trans ?_ hX)
  unfold prA at hP
  rw [Bool.and_eq_true] at hP
  exact S_mono fun j hj => S_mono fun s _ => VF7_prune H (D := fun d => D.getD d []) (T := fun d => T.getD d [])
    (fun d hd => PrOK.of (List.all_eq_true.1 hP.2 d (List.mem_range.2 hd))) 8 (Nat.le_refl _) ⟨0, 0, 0, 0⟩ (2 * j)
    (List.contains_iff_mem.1 (List.all_eq_true.1 hP.1 j hj)) s

end Chess.R7.V
