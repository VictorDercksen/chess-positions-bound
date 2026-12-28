import ChessBound.R7Pat
import ChessBound.R7Shp1
/-!
# Files with one state: forced contents, any weights

Used for one double check pattern and for the bad shapes. An automaton of patterns is the sum over its runs (`VF7_runs`).
-/

namespace Chess.R7
open Count R5 R6

/-- File `f` with one state: factors `E`, weights `W`, forced contents `C`. -/
def file1 (F R df dr : Nat) (E : Nat → Nat → Nat) (W : Nat → Nat → Fl → Nat) (C : Nat → Nat → Nat) (f : Nat) : Fr :=
  { kg := decide (f = F)
    cs := (List.range 8).map fun r => ⟨kmP F R f r, [cell1 F R df dr f r (E f r) (W f r) (C f r) 0]⟩
    inn := [[0]]
    out := [some 0]
    mx := [] }

/-- The contents `y` agree with the code. -/
def fitC (c : Nat) (y : Sh) : Prop := match c with | 0 => True | 1 => y = .m | 4 => y = .w | _ => y = .e

/-- Weight of a cell. -/
def gw1 (u : Nat → Nat → Sh) (F R : Nat) (E : Nat → Nat → Nat) (W : Nat → Nat → Fl → Nat) (C : Nat → Nat → Nat) (f r : Nat) : Nat :=
  if C f r = 1 then 8 * E f r else gwt u F R f r (E f r) (W f r)

section
variable {u : Nat → Nat → Sh} {F R df dr : Nat} (h : Shp u F R df dr)
include h

theorem cell1_step {f r e : Nat} {W : Fl → Nat} {c : Nat} (hW : W .g = W .o) (hf : f < 8) (hr : r < 8) (hc : fitC c (u f r)) (n : Nat) :
    TStep ⟨kmP F R f r, [cell1 F R df dr f r e W c 0]⟩ (u f r) 0 (8 * n + enc (bet u F R f r)) 0
      (8 * (n + R5.mm (u f r)) + enc (bet u F R f (r + 1))) (if c = 1 then 8 * e else gwt u F R f r e W) := by
  have hk := h.king f hf r hr
  have hx := h.other f hf r hr
  have ht0 : (Cl.mk (kmP F R f r) [cell1 F R df dr f r e W c 0]).tm 0 = cell1 F R df dr f r e W c 0 := rfl
  have king : (f = F ∧ r = R) ∨ (f = df ∧ r = dr) → c = 0 := by
    intro hh
    have : u f r = .o ∨ u f r = .x := hh.imp hk.2 hx.2
    unfold fitC at hc
    split at hc
    · rfl
    · rw [hc] at this; rcases this with h | h <;> cases h
    · rw [hc] at this; rcases this with h | h <;> cases h
    · rw [hc] at this; rcases this with h | h <;> cases h
  by_cases hK : (f = F ∧ r = R) ∨ (f = df ∧ r = dr)
  · have h0 := king hK
    subst h0
    have hu : u f r ≠ .e := by rcases hK with h1 | h1
                               · rw [hk.2 h1]; decide
                               · rw [hx.2 h1]; decide
    refine step_man (df := df) (dr := dr) h n hf hr hW hu fun tm ht => ?_
    rw [ht0]
    unfold cell1; unfold mnT at ht
    by_cases h1 : f = F ∧ r = R
    · rw [ite_eq_left h1] at ht ⊢; exact ht
    · rw [ite_eq_right h1] at ht ⊢
      have h2 := hK.resolve_left h1
      rw [ite_eq_left h2] at ht ⊢; exact ht
  · have h1 : ¬(f = F ∧ r = R) := fun h => hK (.inl h)
    have h2 : ¬(f = df ∧ r = dr) := fun h => hK (.inr h)
    have ho : u f r ≠ .o := fun e => h1 (hk.1 e)
    have hx' : u f r ≠ .x := fun e => h2 (hx.1 e)
    unfold cell1 at ht0 ⊢
    rw [ite_eq_right h1, ite_eq_right h2] at ht0 ⊢
    unfold fitC at hc
    split at hc
    · -- free
      by_cases hu : u f r = .e
      · refine step_em h n hf hr _ hu ?_
        rw [ht0]; exact List.mem_cons_self
      · refine step_man (df := df) (dr := dr) h n hf hr hW hu fun tm ht => ?_
        rw [ht0]; exact List.mem_cons_of_mem _ ht
    · -- marked officer
      refine ⟨.of (8 * e) (8 * e) 0, List.mem_singleton.2 rfl, rfl, fun A P Q => ?_⟩
      have := km_trans h n hf hr e (8 * e) (8 * e) ho hx' A P Q
      rw [hc] at this ⊢
      rw [tp_of _ e _ _ _ (pawnRk r)]
      refine Nat.le_trans (Nat.le_of_eq ?_) this
      simp [gy]
    · -- marked pawn
      have hp := h.pawn f hf r hr (.inl hc)
      have key := km_trans h n hf hr e 0 0 ho hx'
      rw [hp] at key
      by_cases hs : absd f F = 1 ∧ r = R + 1
      · refine ⟨.wp e 0, by rw [ht0, ite_eq_left hp, ite_eq_left hs]; exact List.mem_singleton.2 rfl, rfl, fun A P Q => ?_⟩
        have := key A P Q
        rw [hc] at this ⊢
        rw [tp_wp _ e 0 0]
        simpa [gwt, hc, gy] using this
      · refine ⟨.pn e 0, by rw [ht0, ite_eq_left hp, ite_eq_right hs]; exact List.mem_singleton.2 rfl, rfl, fun A P Q => ?_⟩
        have := key A P Q
        rw [hc] at this ⊢
        rw [tp_pn _ e 0 0 _ _ (.inl rfl)]
        simpa [gwt, hc, gy] using this
    · -- forced empty
      rename_i h3 h4 h5
      rw [ite_eq_right h4]
      obtain ⟨tm, t1, t2, t3⟩ := step_em h n hf hr W (e := e) (t := [[.em e 0]]) (j := 0) (j' := 0) hc (List.mem_singleton.2 rfl)
      refine ⟨tm, ?_, t2, t3⟩
      rw [ht0]
      split
      · exact (h3 rfl).elim
      · exact (h4 rfl).elim
      · exact (h5 rfl).elim
      · exact t1

theorem file1_pth {E : Nat → Nat → Nat} {W : Nat → Nat → Fl → Nat} {C : Nat → Nat → Nat} (hW : ∀ f r, W f r .g = W f r .o)
    (hC : ∀ f < 8, ∀ r < 8, fitC (C f r) (u f r)) {f : Nat} (hf : f < 8) :
    FPth7 (file1 F R df dr E W C f) (colOf u f) 0 (Bix u F R f) 0 (Bix u F R (f + 1)) ((List.range 8).map (gw1 u F R E W C f)).prod :=
  file_pth7 h.hR (T := fun r => ⟨kmP F R f r, [cell1 F R df dr f r (E f r) (W f r) (C f r) 0]⟩) rfl rfl rfl (Jc := fun _ => 0)
    (List.mem_singleton.2 rfl) rfl fun _ hr n => cell1_step h (hW _ _) hf hr (hC f hf _ hr) n
end

def gA1 (u : Nat → Nat → Sh) (F R : Nat) (E : Nat → Nat → Nat) (W : Nat → Nat → Fl → Nat) (C : Nat → Nat → Nat) : Nat :=
  ((List.range 8).map fun f => ((List.range 8).map (gw1 u F R E W C f)).prod).prod

/-- The sum over a selection of shapes that fit the forced contents. -/
theorem shapes1 (F R df dr : Nat) (E : Nat → Nat → Nat) (W : Nat → Nat → Fl → Nat) (C : Nat → Nat → Nat) (hW : ∀ f r, W f r .g = W f r .o)
    (H : PS → Nat → Nat) (Q : List (List Sh) → Bool) (g : List (List Sh) → Nat)
    (h : ∀ l ∈ pi (List.replicate 8 Cols), Q l = true → ∃ u : Nat → Nat → Sh, cols u = l ∧ Shp u F R df dr ∧
      (∀ f < 8, ∀ r < 8, fitC (C f r) (u f r)) ∧ g l ≤ gA1 u F R E W C * H (pst u 8) (Bix u F R 8)) :
    S (pi (List.replicate 8 Cols)) (fun l => if Q l then g l else 0) ≤
      S (List.range 8) fun s => VF7 H (file1 F R df dr E W C) 8 ⟨0, 0, 0, 0⟩ 0 s :=
  shapes_le7 F R _ (fun d _ => by simp [file1]) H Q g fun l hl hq => by
    obtain ⟨u, h1, h2, h3, h4⟩ := h l hl hq
    exact ⟨u, fun _ => 0, _, h1, rfl, fun d hd => file1_pth h2 hW h3 hd, h4⟩

/-! ## Runs of an automaton -/

def mixL (mx : List (List (Nat × Nat))) (j : Nat) : List (Nat × Nat) := match mx with | [] => [(1, j)] | _ :: _ => mx.getD j []

theorem mixF_L (mx : List (List (Nat × Nat))) (N : Fn) (j i : Nat) : mixF mx N j i = S (mixL mx j) fun y => y.1 * N y.2 i := by
  cases mx with
  | nil => simp [mixF, mixL]
  | cons a mx => rfl

/-- The runs from state `j` through the last `k` files: factor and forced contents of the files. -/
def runs (au : Nat → Au) : Nat → Nat → List (Nat × List (List Nat))
  | 0, _ => [(1, [])]
  | k + 1, j => ((au (7 - k)).inn.getD j []).flatMap fun s =>
      match (au (7 - k)).cd[s]?, (au (7 - k)).out.getD s none with
      | some c, some j0 => (mixL (au (7 - k)).mx j0).flatMap fun y => (runs au k y.2).map fun z => (y.1 * z.1, c :: z.2)
      | _, _ => []

theorem S_vc7 {α : Type} (l : List α) (Φ : α → List Bool → Fn) (cs : List Cl) (w : List Bool) (j i : Nat) :
    S l (fun a => vc7 (Φ a) cs w j i) = vc7 (fun w j i => S l fun a => Φ a w j i) cs w j i := by
  induction cs generalizing w j i with
  | nil => rfl
  | cons c cs ih =>
    simp only [vc7]
    rw [S_dCl]
    congr 1
    · funext j i; exact ih _ _ _
    · funext j i; rw [S_add, ih, ih]
    · funext j i; exact ih _ _ _

theorem S_fv7 {α : Type} (l : List α) (f : Fr) (Φ : α → List Bool → Fn) (j i : Nat) :
    S l (fun a => fv7 f (Φ a) j i) = fv7 f (fun w j i => S l fun a => Φ a w j i) j i := by
  unfold fv7
  rw [S_comm]
  apply S_congr; intro s _
  split
  · rw [S_dOut]
    refine congrArg (fun g => dOut g i) (funext fun i => ?_)
    rw [S_vc7]
    refine congrArg (fun Φ => vc7 Φ f.cs [] s i) (funext fun w => funext fun s => funext fun i => ?_)
    rw [S_dIn]
    refine congrArg (fun g => dIn g i) (funext fun i => ?_)
    exact Fr.S_o _ _ _ _ _
  · rw [S_vc7]
    refine congrArg (fun Φ => vc7 Φ f.cs [] s i) (funext fun w => funext fun s => funext fun i => ?_)
    exact Fr.S_o _ _ _ _ _

theorem fv7_smul (e : Nat) (f : Fr) (Φ : List Bool → Fn) (j i : Nat) : fv7 f (fun w j i => e * Φ w j i) j i = e * fv7 f Φ j i := by
  have := S_fv7 (List.replicate e ()) f (fun _ => Φ) j i
  simp only [S_replicate] at this
  exact this.symm

theorem VF7_congr (H : PS → Nat → Nat) (fl fl' : Nat → Fr) (k : Nat) (h : ∀ d < k, fl (7 - d) = fl' (7 - d)) : VF7 H fl k = VF7 H fl' k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext π
    simp only [VF7]
    rw [h k (by omega), ih fun d hd => h d (by omega)]

section
variable (F R df dr : Nat)

/-- The files of one pattern: `q` are the forced contents of the last `k` files. -/
def fileC (k : Nat) (q : List (List Nat)) (f : Nat) : Fr :=
  file1 F R df dr (cellE2 df dr) (ofW2 df dr) (fun f r => (q.getD (f + k - 8) []).getD r 0) f

theorem cell1_state {f r e : Nat} {W : Fl → Nat} {c : Nat} (p : Km) (s : Nat) (A B X : Fn) (A' B' X' : Fn) (i : Nat)
    (hA : A s = A' 0) (hB : B s = B' 0) (hX : X s = X' 0) :
    S (cell1 F R df dr f r e W c s) (fun tm => tm.val p (A tm.j) (B tm.j) (X tm.j) i) =
      S (cell1 F R df dr f r e W c 0) (fun tm => tm.val p (A' tm.j) (B' tm.j) (X' tm.j) i) := by
  have hv : ∀ tm tm' : Tm, tm.j = s → tm'.j = 0 → tm.c p = tm'.c p → tm.pw = tm'.pw → tm.sp = tm'.sp →
      tm.val p (A tm.j) (B tm.j) (X tm.j) i = tm'.val p (A' tm'.j) (B' tm'.j) (X' tm'.j) i := by
    intro tm tm' h1 h2 h3 h4 h5
    unfold Tm.val
    rw [h1, h2, h3, h4, h5, hA, hB, hX]
  have hpn : S (if pawnRk r then [if absd f F = 1 ∧ r = R + 1 then Tm.wp e s else .pn e s] else []) (fun tm => tm.val p (A tm.j) (B tm.j) (X tm.j) i) =
      S (if pawnRk r then [if absd f F = 1 ∧ r = R + 1 then Tm.wp e 0 else .pn e 0] else []) (fun tm => tm.val p (A' tm.j) (B' tm.j) (X' tm.j) i) := by
    split
    · split
      · simp only [S_cons, S_nil]; rw [hv (.wp e s) (.wp e 0) rfl rfl rfl rfl rfl]
      · simp only [S_cons, S_nil]; rw [hv (.pn e s) (.pn e 0) rfl rfl rfl rfl rfl]
    · rfl
  have h1 : ∀ {a a' : Tm}, a.j = s → a'.j = 0 → a.c p = a'.c p → a.pw = a'.pw → a.sp = a'.sp →
      S [a] (fun tm => tm.val p (A tm.j) (B tm.j) (X tm.j) i) = S [a'] (fun tm => tm.val p (A' tm.j) (B' tm.j) (X' tm.j) i) := by
    intro a a' h1 h2 h3 h4 h5
    simp only [S_cons, S_nil]; rw [hv a a' h1 h2 h3 h4 h5]
  unfold cell1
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
      · unfold mnT
        rw [ite_eq_right hF, ite_eq_right hD, ite_eq_right hF, ite_eq_right hD]
        simp only [S_cons]
        rw [hv (.em e s) (.em e 0) rfl rfl rfl rfl rfl, hv (.of _ _ s) (.of _ _ 0) rfl rfl rfl rfl rfl]
        congr 2
      · exact h1 rfl rfl rfl rfl rfl
      · exact hpn
      · exact h1 rfl rfl rfl rfl rfl

/-- One inner state of a file of an automaton is a file with one state. -/
theorem vc7_state {f : Nat} {A : Au} {s : Nat} {c : List Nat} (hs : A.cd[s]? = some c) (Φ Φ' : List Bool → Fn) (hΦ : ∀ w, Φ w s = Φ' w 0)
    (l : List Nat) (w : List Bool) :
    vc7 Φ (l.map fun r => ⟨kmP F R f r, (List.range A.cd.length).map fun j => cellQ F R df dr f r ((A.cd.getD j []).getD r 0) j⟩) w s =
      vc7 Φ' (l.map fun r => ⟨kmP F R f r, [cell1 F R df dr f r (cellE2 df dr f r) (ofW2 df dr f r) (c.getD r 0) 0]⟩) w 0 := by
  have hlt : s < A.cd.length := by
    rcases Nat.lt_or_ge s A.cd.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hs; cases hs
  have hg : A.cd.getD s [] = c := by rw [List.getD_eq_getElem?_getD, hs]; rfl
  induction l generalizing w with
  | nil => exact hΦ w
  | cons r l ih =>
    simp only [List.map_cons, vc7]
    funext i
    unfold dCl
    have e1 : (Cl.mk (kmP F R f r) ((List.range A.cd.length).map fun j => cellQ F R df dr f r ((A.cd.getD j []).getD r 0) j)).tm s =
        cell1 F R df dr f r (cellE2 df dr f r) (ofW2 df dr f r) (c.getD r 0) s := by
      refine (getD_range_map _ _ hlt).trans ?_
      rw [hg]; rfl
    have e2 : (Cl.mk (kmP F R f r) [cell1 F R df dr f r (cellE2 df dr f r) (ofW2 df dr f r) (c.getD r 0) 0]).tm 0 =
        cell1 F R df dr f r (cellE2 df dr f r) (ofW2 df dr f r) (c.getD r 0) 0 := rfl
    rw [e1, e2]
    exact cell1_state F R df dr (kmP F R f r) s _
      (fun j i => vc7 Φ (l.map fun r => ⟨kmP F R f r, (List.range A.cd.length).map fun j => cellQ F R df dr f r ((A.cd.getD j []).getD r 0) j⟩) (w ++ [true]) j i +
        vc7 Φ (l.map fun r => ⟨kmP F R f r, (List.range A.cd.length).map fun j => cellQ F R df dr f r ((A.cd.getD j []).getD r 0) j⟩) (w ++ [false]) j i) _ _
      (fun j i => vc7 Φ' (l.map fun r => ⟨kmP F R f r, [cell1 F R df dr f r (cellE2 df dr f r) (ofW2 df dr f r) (c.getD r 0) 0]⟩) (w ++ [true]) j i +
        vc7 Φ' (l.map fun r => ⟨kmP F R f r, [cell1 F R df dr f r (cellE2 df dr f r) (ofW2 df dr f r) (c.getD r 0) 0]⟩) (w ++ [false]) j i) _ i
      (ih w) (funext fun i => by rw [congrFun (ih (w ++ [true])) i, congrFun (ih (w ++ [false])) i]) (ih (w ++ [true]))

theorem fv7_state (f : Nat) (A : Au) (Φ : List Bool → Fn) (j i : Nat) (C : Nat → Nat → Nat → Nat) (hC : ∀ s c, A.cd[s]? = some c → C s f = fun r => c.getD r 0) :
    S (A.inn.getD j []) (fun s => if s < A.cd.length then fv7 (file1 F R df dr (cellE2 df dr) (ofW2 df dr) (C s) f)
      (fun w _ i => (fileP F R df dr f A).o (Φ w) s i) 0 i else 0) ≤ fv7 (fileP F R df dr f A) Φ j i := by
  refine S_mono fun s _ => ?_
  split
  · rename_i hlt
    have hs : A.cd[s]? = some A.cd[s] := List.getElem?_eq_getElem hlt
    refine Nat.le_of_eq ?_
    have e0 : ∀ N : Fn, ∀ i, (file1 F R df dr (cellE2 df dr) (ofW2 df dr) (C s) f).o N 0 i = N 0 i := fun N i => rfl
    show S [0] _ = _
    simp only [S_cons, S_nil, Nat.add_zero]
    have hcs : (file1 F R df dr (cellE2 df dr) (ofW2 df dr) (C s) f).cs =
        (List.range 8).map fun r => ⟨kmP F R f r, [cell1 F R df dr f r (cellE2 df dr f r) (ofW2 df dr f r) (A.cd[s].getD r 0) 0]⟩ := by
      simp only [file1]
      rw [hC s _ hs]
    have hkg : (file1 F R df dr (cellE2 df dr) (ofW2 df dr) (C s) f).kg = (fileP F R df dr f A).kg := rfl
    rw [hkg, hcs]
    split
    · refine congrArg (fun g => dOut g i) ?_
      exact (vc7_state F R df dr hs _ _ (fun w => funext fun i => rfl) _ _).symm
    · exact (congrFun (vc7_state F R df dr hs _ _ (fun w => funext fun i => rfl) _ _) i).symm
  · exact Nat.zero_le _

/-- The value of an automaton is at least the sum over its runs. -/
theorem VF7_runs (H : PS → Nat → Nat) (au : Nat → Au) (k : Nat) (hk : k ≤ 8) (π : PS) (j i : Nat) :
    S (runs au k j) (fun z => z.1 * VF7 H (fileC F R df dr k z.2) k π 0 i) ≤ VF7 H (fun f => fileP F R df dr f (au f)) k π j i := by
  induction k generalizing π j i with
  | zero => simp [runs, VF7]
  | succ k ih =>
    simp only [VF7]
    refine Nat.le_trans ?_ (fv7_state F R df dr (7 - k) (au (7 - k)) _ j i (fun s f r => ((au (7 - k)).cd.getD s []).getD r 0) fun s c hs => by
      funext r; rw [show (au (7 - k)).cd.getD s [] = c by rw [List.getD_eq_getElem?_getD, hs]; rfl])
    simp only [runs]
    rw [S_flatMap]
    refine S_mono fun s _ => ?_
    cases hs : (au (7 - k)).cd[s]? with
    | none => simp [S_nil]
    | some c =>
      have hlt : s < (au (7 - k)).cd.length := by
        rcases Nat.lt_or_ge s (au (7 - k)).cd.length with h | h
        · exact h
        · rw [List.getElem?_eq_none h] at hs; cases hs
      rw [ite_eq_left hlt]
      cases ho : (au (7 - k)).out.getD s none with
      | none => simp [S_nil]
      | some j0 =>
        dsimp only
        -- the value behind the file, as a sum over the runs
        have hV : ∀ (w : List Bool) i, S ((mixL (au (7 - k)).mx j0).flatMap fun y => (runs au k y.2).map fun z => (y.1 * z.1, c :: z.2))
            (fun z => z.1 * VF7 H (fileC F R df dr k z.2.tail) k (act (7 - k) π w) 0 i) ≤
            (fileP F R df dr (7 - k) (au (7 - k))).o (VF7 H (fun f => fileP F R df dr f (au f)) k (act (7 - k) π w)) s i := by
          intro w i
          have e : (fileP F R df dr (7 - k) (au (7 - k))).o (VF7 H (fun f => fileP F R df dr f (au f)) k (act (7 - k) π w)) s i =
              mixF (au (7 - k)).mx (VF7 H (fun f => fileP F R df dr f (au f)) k (act (7 - k) π w)) j0 i := by
            unfold Fr.o
            show (match (au (7 - k)).out.getD s none with | some j => _ | none => 0) = _
            rw [ho]; rfl
          rw [e, mixF_L, S_flatMap]
          refine S_mono fun y _ => ?_
          rw [S_map]
          simp only [List.tail_cons, Nat.mul_assoc]
          rw [S_mul_left]
          exact Nat.mul_le_mul_left _ (ih (by omega) _ _ _)
        have hcd : ∀ r, ((au (7 - k)).cd.getD s []).getD r 0 = c.getD r 0 := by
          intro r; rw [show (au (7 - k)).cd.getD s [] = c by rw [List.getD_eq_getElem?_getD, hs]; rfl]
        refine Nat.le_trans (Nat.le_of_eq ?_) (fv7_mono' (fun w _ i => hV w i))
        rw [← S_fv7 _ _ (fun (z : Nat × List (List Nat)) w _ i => z.1 * VF7 H (fileC F R df dr k z.2.tail) k (act (7 - k) π w) 0 i)]
        apply S_congr; intro z hz
        obtain ⟨y, _, hz⟩ := List.mem_flatMap.1 hz
        obtain ⟨z', _, rfl⟩ := List.mem_map.1 hz
        dsimp only [List.tail_cons]
        rw [fv7_smul (y.1 * z'.1)]
        congr 1
        have e1 : fileC F R df dr (k + 1) (c :: z'.2) (7 - k) = file1 F R df dr (cellE2 df dr) (ofW2 df dr)
            (fun f r => ((au (7 - k)).cd.getD s []).getD r 0) (7 - k) := by
          unfold fileC file1
          simp only [show 7 - k + (k + 1) - 8 = 0 by omega, List.getD_cons_zero, hcd]
        rw [e1]
        have e2 : VF7 H (fileC F R df dr (k + 1) (c :: z'.2)) k = VF7 H (fileC F R df dr k z'.2) k := by
          apply VF7_congr; intro d hd
          unfold fileC file1
          simp only [show 7 - d + (k + 1) - 8 = (7 - d + k - 8) + 1 by omega, List.getD_cons_succ]
        rw [e2]
        exact fv7_const _ _ _
where
  fv7_mono' {f : Fr} {Φ Φ' : List Bool → Fn} {j i : Nat} (h : ∀ w j i, Φ w j i ≤ Φ' w j i) : fv7 f Φ j i ≤ fv7 f Φ' j i := by
    have hv : ∀ (Ψ Ψ' : List Bool → Fn) (cs : List Cl), (∀ w j i, Ψ w j i ≤ Ψ' w j i) → ∀ w j i, vc7 Ψ cs w j i ≤ vc7 Ψ' cs w j i := by
      intro Ψ Ψ' cs hh
      induction cs with
      | nil => exact hh
      | cons c cs ih => exact fun w j i => dCl_mono c (ih w) (fun _ j i => Nat.add_le_add (ih _ j i) (ih _ j i)) (fun _ => ih _) j i
    refine S_mono fun s _ => ?_
    split
    · exact dOut_mono (fun i => hv _ _ _ (fun w s i => dIn_mono (fun i => f.o_mono (fun _ j _ i => h w j i) s i) i) _ _ _) i
    · exact hv _ _ _ (fun w s i => f.o_mono (fun _ j _ i => h w j i) s i) _ _ _
  fv7_const (E : Nat → Nat → Nat) (Φ : List Bool → Fn) (C : Nat → Nat → Nat) {f i : Nat} {W : Nat → Nat → Fl → Nat} :
      fv7 (file1 F R df dr E W C f) Φ 0 i = fv7 (file1 F R df dr E W C f) (fun w _ i => Φ w 0 i) 0 i := by
    show S [0] _ = S [0] _
    simp only [S_cons, S_nil, Nat.add_zero]
    have key : ∀ (Ψ Ψ' : List Bool → Fn) (l : List Nat), (∀ w, Ψ w 0 = Ψ' w 0) → ∀ w,
        vc7 Ψ (l.map fun r => ⟨kmP F R f r, [cell1 F R df dr f r (E f r) (W f r) (C f r) 0]⟩) w 0 =
        vc7 Ψ' (l.map fun r => ⟨kmP F R f r, [cell1 F R df dr f r (E f r) (W f r) (C f r) 0]⟩) w 0 := by
      intro Ψ Ψ' l hh
      induction l with
      | nil => exact hh
      | cons r l ih =>
        intro w
        simp only [List.map_cons, vc7]
        funext i
        unfold dCl
        exact cell1_state F R df dr (kmP F R f r) 0 _
          (fun j i => vc7 Ψ (l.map fun r => ⟨kmP F R f r, [cell1 F R df dr f r (E f r) (W f r) (C f r) 0]⟩) (w ++ [true]) j i +
            vc7 Ψ (l.map fun r => ⟨kmP F R f r, [cell1 F R df dr f r (E f r) (W f r) (C f r) 0]⟩) (w ++ [false]) j i) _ _
          (fun j i => vc7 Ψ' (l.map fun r => ⟨kmP F R f r, [cell1 F R df dr f r (E f r) (W f r) (C f r) 0]⟩) (w ++ [true]) j i +
            vc7 Ψ' (l.map fun r => ⟨kmP F R f r, [cell1 F R df dr f r (E f r) (W f r) (C f r) 0]⟩) (w ++ [false]) j i) _ i
          (ih w) (funext fun i => by rw [congrFun (ih (w ++ [true])) i, congrFun (ih (w ++ [false])) i]) (ih (w ++ [true]))
    have hcs : (file1 F R df dr E W C f).cs = (List.range 8).map fun r => ⟨kmP F R f r, [cell1 F R df dr f r (E f r) (W f r) (C f r) 0]⟩ := rfl
    rw [hcs]
    split
    · exact congrArg (fun g => dOut g i) (key (fun w s => dIn ((file1 F R df dr E W C f).o (Φ w) s))
        (fun w s => dIn ((file1 F R df dr E W C f).o (fun _ i => Φ w 0 i) s)) (List.range 8) (fun w => rfl) [])
    · exact congrFun (key (fun w => (file1 F R df dr E W C f).o (Φ w)) (fun w => (file1 F R df dr E W C f).o (fun _ i => Φ w 0 i))
        (List.range 8) (fun w => rfl) []) i
end

end Chess.R7
