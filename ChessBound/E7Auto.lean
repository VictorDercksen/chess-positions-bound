import ChessBound.E7Shp
/-!
# The value of an automaton is at least the sum over its runs

For the functions of the machine (`HC7`), because the certificate holds for the files of one pattern only.
-/

namespace Chess.R7.Ep
open Count R5 R6

section
variable (F R df dr : Nat)

theorem cellE_state {f r e : Nat} {W : Fl → Nat} {c : Nat} (p : Km) (s : Nat) (A B X : Fn) (A' B' X' : Fn) (i : Nat)
    (hA : A s = A' 0) (hB : B s = B' 0) (hX : X s = X' 0) :
    S (cellE F R df dr f r e W c s) (fun tm => tm.val p (A tm.j) (B tm.j) (X tm.j) i) =
      S (cellE F R df dr f r e W c 0) (fun tm => tm.val p (A' tm.j) (B' tm.j) (X' tm.j) i) := by
  have hv : ∀ tm tm' : Tm, tm.j = s → tm'.j = 0 → tm.c p = tm'.c p → tm.pw = tm'.pw → tm.sp = tm'.sp →
      tm.val p (A tm.j) (B tm.j) (X tm.j) i = tm'.val p (A' tm'.j) (B' tm'.j) (X' tm'.j) i := by
    intro tm tm' h1 h2 h3 h4 h5
    unfold Tm.val
    rw [h1, h2, h3, h4, h5, hA, hB, hX]
  have h1 : ∀ {a a' : Tm}, a.j = s → a'.j = 0 → a.c p = a'.c p → a.pw = a'.pw → a.sp = a'.sp →
      S [a] (fun tm => tm.val p (A tm.j) (B tm.j) (X tm.j) i) = S [a'] (fun tm => tm.val p (A' tm.j) (B' tm.j) (X' tm.j) i) := by
    intro a a' h1 h2 h3 h4 h5
    simp only [S_cons, S_nil]; rw [hv a a' h1 h2 h3 h4 h5]
  unfold cellE
  split
  · split
    · exact h1 rfl rfl rfl rfl rfl
    · rfl
  · rename_i hF
    split
    · split
      · exact h1 rfl rfl rfl rfl rfl
      · rfl
    · rename_i hD
      split
      · unfold mnTE
        rw [ite_eq_right hF, ite_eq_right hD, ite_eq_right hF, ite_eq_right hD]
        simp only [S_cons]
        rw [hv (.em e s) (.em e 0) rfl rfl rfl rfl rfl, hv (.of _ _ s) (.of _ _ 0) rfl rfl rfl rfl rfl]
        congr 2
        split
        · exact h1 rfl rfl rfl rfl rfl
        · rfl
      · split
        · exact h1 rfl rfl rfl rfl rfl
        · rfl
      · exact h1 rfl rfl rfl rfl rfl

variable (E : Nat → Nat → Nat) (W : Nat → Nat → Fl → Nat)

theorem gG_state {f : Nat} {cd : List (List Nat)} {s : Nat} (hs : s < cd.length) {N N' : Nat → Fn} {X X' : Nat → Nat → Fn}
    (hN : ∀ t, N t s = N' t 0) (hX : ∀ k t, X k t s = X' k t 0) (l : List Nat) :
    gG (l.map fun r => ⟨kmP F R f r, (List.range cd.length).map fun j => cellE F R df dr f r (E f r) (W f r) ((cd.getD j []).getD r 0) j⟩) N X s =
      gG (l.map fun r => ⟨kmP F R f r, [cellE F R df dr f r (E f r) (W f r) ((cd.getD s []).getD r 0) 0]⟩) N' X' 0 := by
  induction l generalizing N N' X X' with
  | nil => exact hN 0
  | cons r l ih =>
    simp only [List.map_cons, gG]
    funext i
    unfold dCl
    have e1 : (Cl.mk (kmP F R f r) ((List.range cd.length).map fun j => cellE F R df dr f r (E f r) (W f r) ((cd.getD j []).getD r 0) j)).tm s =
        cellE F R df dr f r (E f r) (W f r) ((cd.getD s []).getD r 0) s := getD_range_map _ _ hs
    have e2 : (Cl.mk (kmP F R f r) [cellE F R df dr f r (E f r) (W f r) ((cd.getD s []).getD r 0) 0]).tm 0 =
        cellE F R df dr f r (E f r) (W f r) ((cd.getD s []).getD r 0) 0 := rfl
    rw [e1, e2]
    exact cellE_state F R df dr (kmP F R f r) s _ _ _ _ _ _ i (ih hN hX) (ih (fun t => hN (t + 1)) fun k => hX (k + 1))
      (ih (hX 0) fun _ _ => rfl)

theorem o_ite (f : Fr) (p : Prop) [Decidable p] (N : Fn) (s : Nat) : f.o (fun j i => if p then N j i else 0) s = fun i => if p then f.o N s i else 0 := by
  funext i
  by_cases h : p
  · simp only [h, ite_true]
  · simp only [h, ite_false]
    have := Fr.S_o ([] : List Nat) f (fun _ => N) s i
    simpa using this.symm

/-- One inner state of a file. -/
theorem ET7_state {f : Nat} {A : Au} {C : Nat → Nat → Nat} {s : Nat} (hs : s < A.cd.length) (hC : ∀ r, C f r = (A.cd.getD s []).getD r 0)
    {Ψ Ψ' : Nat → Fn} (hΨ : ∀ τ, Ψ' τ 0 = (fileE F R df dr E W f A).o (Ψ τ) s) (j i : Nat) (h : s ∈ A.inn.getD j []) :
    ∃ g : Nat → Nat, (∀ i, ET7 (file1E F R df dr E W C f) Ψ' 0 i ≤ g i) ∧ ∀ i, (if (fileE F R df dr E W f A).kg then
        dOut (gG (fileE F R df dr E W f A).cs (fun t s => dIn ((fileE F R df dr E W f A).o (fun j i => if t < 7 then Ψ t j i else 0) s))
          (fun k t s => dIn ((fileE F R df dr E W f A).o (fun j i => if (fileE F R df dr E W f A).cs.any Cl.sp = true ∧ k + t ≤ 5 then Ψ (xt k t) j i else 0) s)) s) i
      else gG (fileE F R df dr E W f A).cs (fun t => (fileE F R df dr E W f A).o fun j i => if t < 7 then Ψ t j i else 0)
        (fun k t => (fileE F R df dr E W f A).o fun j i => if (fileE F R df dr E W f A).cs.any Cl.sp = true ∧ k + t ≤ 5 then Ψ (xt k t) j i else 0) s i) = g i := by
  refine ⟨_, fun i => ?_, fun i => rfl⟩
  have hcs : (file1E F R df dr E W C f).cs =
      (List.range 8).map fun r => ⟨kmP F R f r, [cellE F R df dr f r (E f r) (W f r) ((A.cd.getD s []).getD r 0) 0]⟩ := by
    simp only [file1E, hC]
  have hsp : (file1E F R df dr E W C f).cs.any Cl.sp = true → (fileE F R df dr E W f A).cs.any Cl.sp = true := by
    rw [hcs]
    intro h
    obtain ⟨c, h1, h2⟩ := List.any_eq_true.1 h
    obtain ⟨r, h3, rfl⟩ := List.mem_map.1 h1
    refine List.any_eq_true.2 ⟨_, List.mem_map.2 ⟨r, h3, rfl⟩, ?_⟩
    obtain ⟨l, h4, h5⟩ := List.any_eq_true.1 h2
    cases List.mem_singleton.1 h4
    obtain ⟨tm, h6, h7⟩ := List.any_eq_true.1 h5
    refine List.any_eq_true.2 ⟨_, List.mem_map.2 ⟨s, List.mem_range.2 hs, rfl⟩, ?_⟩
    rw [List.any_eq_true]
    unfold cellE at h6 ⊢
    split at h6
    · split at h6
      · cases List.mem_singleton.1 h6; cases h7
      · cases h6
    · rename_i hF
      rw [ite_eq_right hF]
      split at h6
      · split at h6
        · cases List.mem_singleton.1 h6; cases h7
        · cases h6
      · rename_i hD
        rw [ite_eq_right hD]
        split at h6
        · unfold mnTE at h6
          rw [ite_eq_right hF, ite_eq_right hD] at h6
          rcases List.mem_cons.1 h6 with rfl | h6
          · cases h7
          · rcases List.mem_cons.1 h6 with rfl | h6
            · cases h7
            · split at h6
              · cases List.mem_singleton.1 h6; cases h7
              · cases h6
        · rename_i hc
          split at h6
          · rename_i hp
            exact ⟨.wp (E f r) s, by simp [hp], rfl⟩
          · cases h6
        · cases List.mem_singleton.1 h6; cases h7
  have o1 : ∀ N : Fn, (file1E F R df dr E W C f).o N 0 = N 0 := fun N => rfl
  show S [0] _ ≤ _
  rw [S_cons, S_nil, Nat.add_zero]
  have hkg : (file1E F R df dr E W C f).kg = (fileE F R df dr E W f A).kg := rfl
  have hN : ∀ t, (file1E F R df dr E W C f).o (fun j i => if t < 7 then Ψ' t j i else 0) 0 =
      (fileE F R df dr E W f A).o (fun j i => if t < 7 then Ψ t j i else 0) s := fun t => by
    rw [o_ite, o_ite]; funext i; rw [← hΨ]; rfl
  have hX : ∀ k t i, (file1E F R df dr E W C f).o (fun j i => if (file1E F R df dr E W C f).cs.any Cl.sp = true ∧ k + t ≤ 5 then Ψ' (xt k t) j i else 0) 0 i ≤
      (fileE F R df dr E W f A).o (fun j i => if (fileE F R df dr E W f A).cs.any Cl.sp = true ∧ k + t ≤ 5 then Ψ (xt k t) j i else 0) s i := fun k t i => by
    rw [o_ite, o_ite, ← hΨ]
    dsimp only
    split
    · rename_i h1; rw [ite_eq_left ⟨hsp h1.1, h1.2⟩]; exact Nat.le_refl _
    · exact Nat.zero_le _
  rw [hkg]
  -- functions of the state 0 only
  let N0 : Nat → Fn := fun t _ => (fileE F R df dr E W f A).o (fun j i => if t < 7 then Ψ t j i else 0) s
  let X0 : Nat → Nat → Fn := fun k t _ => (fileE F R df dr E W f A).o (fun j i => if (fileE F R df dr E W f A).cs.any Cl.sp = true ∧ k + t ≤ 5 then Ψ (xt k t) j i else 0) s
  have hc2 : (fileE F R df dr E W f A).cs = (List.range 8).map fun r => ⟨kmP F R f r, (List.range A.cd.length).map fun j =>
      cellE F R df dr f r (E f r) (W f r) ((A.cd.getD j []).getD r 0) j⟩ := rfl
  -- values in the state 0 behind the cells
  have zero : ∀ (N N' : Nat → Fn) (X X' : Nat → Nat → Fn), (∀ t i, N t 0 i ≤ N' t 0 i) → (∀ k t i, X k t 0 i ≤ X' k t 0 i) → ∀ i,
      gG (file1E F R df dr E W C f).cs N X 0 i ≤ gG (file1E F R df dr E W C f).cs N' X' 0 i := by
    intro N N' X X' h1 h2 i
    rw [hcs]
    have hz : ∀ (M : Nat → Fn) (Y : Nat → Nat → Fn), gG ((List.range 8).map fun r => ⟨kmP F R f r, [cellE F R df dr f r (E f r) (W f r) ((A.cd.getD s []).getD r 0) 0]⟩) M Y 0 =
        gG ((List.range 8).map fun r => ⟨kmP F R f r, [cellE F R df dr f r (E f r) (W f r) ((A.cd.getD s []).getD r 0) 0]⟩) (fun t _ => M t 0) (fun k t _ => Y k t 0) 0 := by
      intro M Y
      have a := gG_state F R df dr E W (f := f) (cd := [A.cd.getD s []]) (s := 0) (by simp) (N := M) (N' := fun t _ => M t 0) (X := Y) (X' := fun k t _ => Y k t 0)
        (fun _ => rfl) (fun _ _ => rfl) (List.range 8)
      exact a
    rw [hz N X, hz N' X']
    exact gG_mono _ _ (Nat.le_refl _) (fun t _ _ i => h1 t i) (fun _ k t _ _ i => h2 k t i) 0 i
  split
  · refine dOut_mono (fun i => ?_) i
    rw [hc2, gG_state F R df dr E W hs (N' := fun t _ => dIn (N0 t 0)) (X' := fun k t _ => dIn (X0 k t 0)) (fun _ => rfl) (fun _ _ => rfl), ← hcs]
    refine zero _ _ _ _ (fun t i => ?_) (fun k t i => ?_) i
    · exact dIn_mono (fun i => by rw [hN]; exact Nat.le_refl _) i
    · exact dIn_mono (fun i => hX k t i) i
  · rw [hc2, gG_state F R df dr E W hs (N' := N0) (X' := X0) (fun _ => rfl) (fun _ _ => rfl), ← hcs]
    refine zero _ _ _ _ (fun t i => ?_) (fun k t i => ?_) i
    · rw [hN]; exact Nat.le_refl _
    · exact hX k t i

/-- The files of one pattern: `q` are the forced contents of the last `k` files. -/
def fileCE (k : Nat) (q : List (List Nat)) (f : Nat) : Fr := file1E F R df dr E W (fun f r => (q.getD (f + k - 8) []).getD r 0) f

/-- The value of an automaton is at least the sum over its runs. -/
theorem HC7_runs (B : Mch) (top : Nat → Nat → Nat) (au : Nat → Au) (k : Nat) (hk : k ≤ 8) (t j i : Nat) :
    S (runs au k j) (fun z => z.1 * HC7 B top (fileCE F R df dr E W k z.2) k t 0 i) ≤ HC7 B top (fun f => fileE F R df dr E W f (au f)) k t j i := by
  induction k generalizing t j i with
  | zero => simp [runs, HC7]
  | succ k ih =>
    simp only [runs]
    rw [S_flatMap]
    show _ ≤ ET7 (fileE F R df dr E W (7 - k) (au (7 - k))) _ j i
    unfold ET7
    refine S_mono fun s hsj => ?_
    cases hs : (au (7 - k)).cd[s]? with
    | none => simp [S_nil]
    | some c =>
      have hlt : s < (au (7 - k)).cd.length := by
        rcases Nat.lt_or_ge s (au (7 - k)).cd.length with h | h
        · exact h
        · rw [List.getElem?_eq_none h] at hs; cases hs
      cases ho : (au (7 - k)).out.getD s none with
      | none => simp [S_nil]
      | some j0 =>
        dsimp only
        have hcd : ∀ r, c.getD r 0 = ((au (7 - k)).cd.getD s []).getD r 0 := by
          intro r; rw [show (au (7 - k)).cd.getD s [] = c by rw [List.getD_eq_getElem?_getD, hs]; rfl]
        let Ψ : Nat → Fn := fun τ j i => S (B (7 - k) t τ) fun z => z.1 * HC7 B top (fun f => fileE F R df dr E W f (au f)) k z.2 j i
        let C : Nat → Nat → Nat := fun _ r => c.getD r 0
        obtain ⟨g, g1, g2⟩ := ET7_state F R df dr E W (f := 7 - k) (A := au (7 - k)) (C := C) hlt hcd
          (Ψ := Ψ) (Ψ' := fun τ _ => (fileE F R df dr E W (7 - k) (au (7 - k))).o (Ψ τ) s) (fun _ => rfl) j i hsj
        rw [g2 i]
        refine Nat.le_trans ?_ (g1 i)
        let Z := (mixL (au (7 - k)).mx j0).flatMap fun y => (runs au k y.2).map fun z => (y.1 * z.1, c :: z.2)
        have e0 : ∀ z ∈ Z, z.1 * HC7 B top (fileCE F R df dr E W (k + 1) z.2) (k + 1) t 0 i =
            ET7 (file1E F R df dr E W C (7 - k)) (fun τ j i => z.1 * S (B (7 - k) t τ) fun w => w.1 * HC7 B top (fileCE F R df dr E W k z.2.tail) k w.2 j i) 0 i := by
          intro z hz
          obtain ⟨y, _, hz⟩ := List.mem_flatMap.1 hz
          obtain ⟨z', _, rfl⟩ := List.mem_map.1 hz
          rw [ET7_smul]
          congr 1
          show ET7 (fileCE F R df dr E W (k + 1) (c :: z'.2) (7 - k)) _ 0 i = _
          have e1 : fileCE F R df dr E W (k + 1) (c :: z'.2) (7 - k) = file1E F R df dr E W C (7 - k) := by
            unfold fileCE file1E
            simp only [show 7 - k + (k + 1) - 8 = 0 by omega, List.getD_cons_zero, C]
          rw [e1]
          have e2 : HC7 B top (fileCE F R df dr E W (k + 1) (c :: z'.2)) k = HC7 B top (fileCE F R df dr E W k z'.2) k := by
            apply HC7_congr; intro d hd
            unfold fileCE file1E
            simp only [show 7 - d + (k + 1) - 8 = (7 - d + k - 8) + 1 by omega, List.getD_cons_succ]
          simp only [e2, List.tail_cons]
        rw [S_congr e0, S_ET7]
        refine ET7_mono _ (fun τ _ j hj i => ?_) 0 i
        have hj0 : j = 0 := by
          obtain ⟨s', j1, h1, h2⟩ := hj
          have h2 : j = j1 := h2
          subst h2
          cases s' with
          | zero => exact (Option.some.inj h1).symm
          | succ s' => cases s' <;> cases h1
        subst hj0
        have e3 : (fileE F R df dr E W (7 - k) (au (7 - k))).o (Ψ τ) s i = S (mixL (au (7 - k)).mx j0) fun y => y.1 * Ψ τ y.2 i := by
          unfold Fr.o
          show (match (au (7 - k)).out.getD s none with | some j => _ | none => 0) = _
          rw [ho]; exact mixF_L _ _ _ _
        rw [e3]
        simp only [Z]
        rw [S_flatMap]
        refine S_mono fun y _ => ?_
        rw [S_map]
        simp only [List.tail_cons, Nat.mul_assoc]
        rw [S_mul_left]
        refine Nat.mul_le_mul_left _ ?_
        simp only [← S_mul_left]
        rw [S_comm]
        refine S_mono fun w _ => ?_
        rw [S_congr (g := fun z => w.1 * (z.1 * HC7 B top (fileCE F R df dr E W k z.2) k w.2 0 i)) fun z _ => by ac_rfl, S_mul_left]
        exact Nat.mul_le_mul_left _ (ih (by omega) _ _ _)
end

end Chess.R7.Ep
