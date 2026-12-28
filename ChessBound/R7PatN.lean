import ChessBound.R7Pairs
/-!
# Two checkers: the surplus with the patterns

The automaton of the patterns with any weights of the officers. The marked men are on given squares and have weight 1, so the runs for the colors lose little.
-/

namespace Chess.R7
open Count R5 R6 DC

def cellQN (F R df dr : Nat) (E : Nat → Nat → Nat) (W : Nat → Nat → Fl → Nat) (f r c j : Nat) : List Tm := cell1 F R df dr f r (E f r) (W f r) c j

/-- File `f` with the part `A` of the automaton, factors `E`, weights `W`. -/
def fileQN (F R df dr : Nat) (E : Nat → Nat → Nat) (W : Nat → Nat → Fl → Nat) (f : Nat) (A : Au) : Fr :=
  { kg := decide (f = F)
    cs := (List.range 8).map fun r => ⟨kmP F R f r, (List.range A.cd.length).map fun j => cellQN F R df dr E W f r ((A.cd.getD j []).getD r 0) j⟩
    inn := A.inn
    out := A.out
    mx := A.mx }

section
variable (F R df dr : Nat) (E : Nat → Nat → Nat) (W : Nat → Nat → Fl → Nat)

/-- The files of one pattern: `q` are the forced contents of the last `k` files. -/
def fileCN (k : Nat) (q : List (List Nat)) (f : Nat) : Fr :=
  file1 F R df dr E W (fun f r => (q.getD (f + k - 8) []).getD r 0) f

/-- One inner state of a file of an automaton is a file with one state. -/
theorem vc7_stateN {f : Nat} {A : Au} {s : Nat} {c : List Nat} (hs : A.cd[s]? = some c) (Φ Φ' : List Bool → Fn) (hΦ : ∀ w, Φ w s = Φ' w 0)
    (l : List Nat) (w : List Bool) :
    vc7 Φ (l.map fun r => ⟨kmP F R f r, (List.range A.cd.length).map fun j => cellQN F R df dr E W f r ((A.cd.getD j []).getD r 0) j⟩) w s =
      vc7 Φ' (l.map fun r => ⟨kmP F R f r, [cell1 F R df dr f r (E f r) (W f r) (c.getD r 0) 0]⟩) w 0 := by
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
    have e1 : (Cl.mk (kmP F R f r) ((List.range A.cd.length).map fun j => cellQN F R df dr E W f r ((A.cd.getD j []).getD r 0) j)).tm s =
        cell1 F R df dr f r (E f r) (W f r) (c.getD r 0) s := by
      refine (getD_range_map _ _ hlt).trans ?_
      rw [hg]; rfl
    have e2 : (Cl.mk (kmP F R f r) [cell1 F R df dr f r (E f r) (W f r) (c.getD r 0) 0]).tm 0 =
        cell1 F R df dr f r (E f r) (W f r) (c.getD r 0) 0 := rfl
    rw [e1, e2]
    exact cell1_state F R df dr (kmP F R f r) s _
      (fun j i => vc7 Φ (l.map fun r => ⟨kmP F R f r, (List.range A.cd.length).map fun j => cellQN F R df dr E W f r ((A.cd.getD j []).getD r 0) j⟩) (w ++ [true]) j i +
        vc7 Φ (l.map fun r => ⟨kmP F R f r, (List.range A.cd.length).map fun j => cellQN F R df dr E W f r ((A.cd.getD j []).getD r 0) j⟩) (w ++ [false]) j i) _ _
      (fun j i => vc7 Φ' (l.map fun r => ⟨kmP F R f r, [cell1 F R df dr f r (E f r) (W f r) (c.getD r 0) 0]⟩) (w ++ [true]) j i +
        vc7 Φ' (l.map fun r => ⟨kmP F R f r, [cell1 F R df dr f r (E f r) (W f r) (c.getD r 0) 0]⟩) (w ++ [false]) j i) _ i
      (ih w) (funext fun i => by rw [congrFun (ih (w ++ [true])) i, congrFun (ih (w ++ [false])) i]) (ih (w ++ [true]))

theorem fv7_stateN (f : Nat) (A : Au) (Φ : List Bool → Fn) (j i : Nat) (C : Nat → Nat → Nat → Nat) (hC : ∀ s c, A.cd[s]? = some c → C s f = fun r => c.getD r 0) :
    S (A.inn.getD j []) (fun s => if s < A.cd.length then fv7 (file1 F R df dr E W (C s) f)
      (fun w _ i => (fileQN F R df dr E W f A).o (Φ w) s i) 0 i else 0) ≤ fv7 (fileQN F R df dr E W f A) Φ j i := by
  refine S_mono fun s _ => ?_
  split
  · rename_i hlt
    have hs : A.cd[s]? = some A.cd[s] := List.getElem?_eq_getElem hlt
    refine Nat.le_of_eq ?_
    have e0 : ∀ N : Fn, ∀ i, (file1 F R df dr E W (C s) f).o N 0 i = N 0 i := fun N i => rfl
    show S [0] _ = _
    simp only [S_cons, S_nil, Nat.add_zero]
    have hcs : (file1 F R df dr E W (C s) f).cs =
        (List.range 8).map fun r => ⟨kmP F R f r, [cell1 F R df dr f r (E f r) (W f r) (A.cd[s].getD r 0) 0]⟩ := by
      simp only [file1]
      rw [hC s _ hs]
    have hkg : (file1 F R df dr E W (C s) f).kg = (fileQN F R df dr E W f A).kg := rfl
    rw [hkg, hcs]
    split
    · refine congrArg (fun g => dOut g i) ?_
      exact (vc7_stateN F R df dr E W hs _ _ (fun w => funext fun i => rfl) _ _).symm
    · exact (congrFun (vc7_stateN F R df dr E W hs _ _ (fun w => funext fun i => rfl) _ _) i).symm
  · exact Nat.zero_le _

/-- The value of an automaton is at least the sum over its runs. -/
theorem VF7_runsN (H : PS → Nat → Nat) (au : Nat → Au) (k : Nat) (hk : k ≤ 8) (π : PS) (j i : Nat) :
    S (runs au k j) (fun z => z.1 * VF7 H (fileCN F R df dr E W k z.2) k π 0 i) ≤ VF7 H (fun f => fileQN F R df dr E W f (au f)) k π j i := by
  induction k generalizing π j i with
  | zero => simp [runs, VF7]
  | succ k ih =>
    simp only [VF7]
    refine Nat.le_trans ?_ (fv7_stateN F R df dr E W (7 - k) (au (7 - k)) _ j i (fun s f r => ((au (7 - k)).cd.getD s []).getD r 0) fun s c hs => by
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
            (fun z => z.1 * VF7 H (fileCN F R df dr E W k z.2.tail) k (act (7 - k) π w) 0 i) ≤
            (fileQN F R df dr E W (7 - k) (au (7 - k))).o (VF7 H (fun f => fileQN F R df dr E W f (au f)) k (act (7 - k) π w)) s i := by
          intro w i
          have e : (fileQN F R df dr E W (7 - k) (au (7 - k))).o (VF7 H (fun f => fileQN F R df dr E W f (au f)) k (act (7 - k) π w)) s i =
              mixF (au (7 - k)).mx (VF7 H (fun f => fileQN F R df dr E W f (au f)) k (act (7 - k) π w)) j0 i := by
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
        rw [← S_fv7 _ _ (fun (z : Nat × List (List Nat)) w _ i => z.1 * VF7 H (fileCN F R df dr E W k z.2.tail) k (act (7 - k) π w) 0 i)]
        apply S_congr; intro z hz
        obtain ⟨y, _, hz⟩ := List.mem_flatMap.1 hz
        obtain ⟨z', _, rfl⟩ := List.mem_map.1 hz
        dsimp only [List.tail_cons]
        rw [fv7_smul (y.1 * z'.1)]
        congr 1
        have e1 : fileCN F R df dr E W (k + 1) (c :: z'.2) (7 - k) = file1 F R df dr E W
            (fun f r => ((au (7 - k)).cd.getD s []).getD r 0) (7 - k) := by
          unfold fileCN file1
          simp only [show 7 - k + (k + 1) - 8 = 0 by omega, List.getD_cons_zero, hcd]
        rw [e1]
        have e2 : VF7 H (fileCN F R df dr E W (k + 1) (c :: z'.2)) k = VF7 H (fileCN F R df dr E W k z'.2) k := by
          apply VF7_congr; intro d hd
          unfold fileCN file1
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

theorem file1_codeN {F R df dr : Nat} (E : Nat → Nat → Nat) (W : Nat → Nat → Fl → Nat) (K : Sq) (q : DC.Pat) {f : Nat} (hf : f < 8) :
    file1 F R df dr E W (codeQ K q) f = fileCN F R df dr E W 8 (rowsQ K q) f := by
  unfold fileCN file1
  have : ∀ r < 8, ((rowsQ K q).getD (f + 8 - 8) []).getD r 0 = codeQ K q f r := by
    intro r hr
    unfold rowsQ
    rw [Nat.add_sub_cancel, getD_range_map _ _ hf, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hr]; rfl
  simp only [Fr.mk.injEq, true_and, and_true]
  apply List.map_congr_left; intro r hr
  rw [this r (List.mem_range.1 hr)]

theorem auto_geN {DK F R df dr : Nat} (E : Nat → Nat → Nat) (W : Nat → Nat → Fl → Nat) {au : Nat → Au} (h : AuOK DK df dr au) (H : PS → Nat → Nat) (s : Nat) :
    S (pats DK (qs df dr)) (fun q => rT q.ty * VF7 H (file1 F R df dr E W (codeQ (qs df dr) q)) 8 ⟨0, 0, 0, 0⟩ 0 s) ≤
      VF7 H (fun f => fileQN F R df dr E W f (au f)) 8 ⟨0, 0, 0, 0⟩ 0 s := by
  refine Nat.le_trans ?_ (VF7_runsN F R df dr E W H au 8 (Nat.le_refl _) ⟨0, 0, 0, 0⟩ 0 s)
  refine Nat.le_trans (Nat.le_of_eq ?_) (covB_ok h fun c => VF7 H (fileCN F R df dr E W 8 c) 8 ⟨0, 0, 0, 0⟩ 0 s)
  rw [S_map]
  apply S_congr; intro q _
  dsimp only
  rw [VF7_congr H _ (fileCN F R df dr E W 8 (rowsQ (qs df dr) q)) 8 fun d hd => file1_codeN E W _ _ (by omega)]


theorem RunP.ofQ {DK F R df dr : Nat} {E : Nat → Nat → Nat} {W : Nat → Nat → Fl → Nat} (hW : ∀ f r, W f r .g = W f r .o) {au : Nat → Au} (hA : AuOK DK df dr au)
    {H : PS → Nat → Nat} {X : Nat} (hX : S (List.range 8) (fun s => VF7 H (fun f => fileQN F R df dr E W f (au f)) 8 ⟨0, 0, 0, 0⟩ 0 s) ≤ X) :
    RunP DK F R df dr (fun q u => gA1 u F R E W (codeQ (qs df dr) q)) H X := fun Q g h => by
  refine Nat.le_trans (S_mono fun q _ => Nat.mul_le_mul_left _ (shapes1 F R df dr E W (codeQ (qs df dr) q) hW
    H (Q q) (g q) fun l h1 h2 => h q l h1 h2)) (Nat.le_trans ?_ hX)
  simp only [← S_mul_left]
  rw [S_comm]
  exact S_mono fun s _ => auto_geN E W hA H s

/-- Weight of an officer that is not marked in the run for the color `X`. -/
def WC3 (p q : Nat) (X : Bool) (df dr e f r : Nat) (m : Fl) : Nat :=
  (e * (wM m * wD2 (dcls df dr f r) * betN p q X ⟨m, dcls df dr f r, (f + r) % 2 == 0⟩) + (64 * (p * q) - 1)) / (64 * (p * q))
theorem WC3_g (p q : Nat) (X : Bool) (df dr e : Nat) (f r : Nat) : WC3 p q X df dr e f r .g = WC3 p q X df dr e f r .o := by
  unfold WC3; cases dcls df dr f r <;> rfl

theorem gC3_ge {u : Nat → Nat → Sh} {F R df dr e p q : Nat} {K : Sq} {Q : DC.Pat} (X : Bool) (h : Shp u F R df dr) (hm : Mks u ((mkS Q).map sfr))
    (hq : 0 < q) (hpq : q ≤ p) :
    EwB F R df dr e * (wt62 (ofl62 u F R df dr ((mkS Q).map sfr)) * 512 ^ ((mkS Q).map sfr).length) * ind X (ofl62 u F R df dr ((mkS Q).map sfr)) * p ≤
      q * gA1 u F R (fun _ _ => e) (WC3 p q X df dr e) (codeQ K Q) * 64 ^ offs u 8 := by
  have hpq0 : 0 < p * q := Nat.mul_pos (by omega) hq
  let w := fun x : Nat × Nat => if x ∈ (mkS Q).map sfr then 512 * (p * q) else
    wM (mcls u F R x.1 x.2) * wD2 (dcls df dr x.1 x.2) * betN p q X ⟨mcls u F R x.1 x.2, dcls df dr x.1 x.2, (x.1 + x.2) % 2 == 0⟩
  have h1 : EwB F R df dr e * ((opos u).map w).prod ≤ gA1 u F R (fun _ _ => e) (WC3 p q X df dr e) (codeQ K Q) * (64 * (p * q)) ^ offs u 8 := by
    refine PP_ge (g := gw1 u F R (fun _ _ => e) (WC3 p q X df dr e) (codeQ K Q)) fun f hf r hr => ?_
    by_cases hc : codeQ K Q f r = 1
    · have hmem := (code_one hf hr).1 hc
      have hu : u f r = .m := by
        have : (f, r) ∈ opos u := hm.perm.subset (List.mem_append_right _ hmem)
        exact (mem_opos this).2.2
      have e0 : gw1 u F R (fun _ _ => e) (WC3 p q X df dr e) (codeQ K Q) f r = 8 * e := by unfold gw1; exact ite_eq_left hc
      have hk : ¬((f = F ∧ r = R) ∨ (f = df ∧ r = dr)) := by
        rintro (h1 | h1)
        · rw [(h.king f hf r hr).2 h1] at hu; cases hu
        · rw [(h.other f hf r hr).2 h1] at hu; cases hu
      rw [e0]
      unfold eK7
      simp only [w]
      rw [ite_eq_right hk, ite_eq_left hu, ite_eq_left hmem]
      simp only [R5.mm, hu, ite_true, Nat.pow_one]
      exact Nat.le_of_eq (by rw [show (512 : Nat) = 8 * 64 from rfl]; ac_rfl)
    · have e0 : gw1 u F R (fun _ _ => e) (WC3 p q X df dr e) (codeQ K Q) f r = gwt u F R f r e (WC3 p q X df dr e f r) := by
        unfold gw1; exact ite_eq_right hc
      rw [e0]
      refine gwt_ge h hf hr fun _ => ?_
      simp only [w]
      rw [ite_eq_right fun h => hc ((code_one hf hr).2 h)]
      exact ceil_ge _ (by omega : 0 < 64 * (p * q))
  have h2 : ((opos u).map w).prod = wt62 (ofl62 u F R df dr ((mkS Q).map sfr)) * ((ofl62 u F R df dr ((mkS Q).map sfr)).map (betN p q X)).prod *
      (512 * (p * q)) ^ ((mkS Q).map sfr).length := by
    rw [← prod_perm (hm.perm.map w), List.map_append, List.prod_append]
    congr 1
    · have a : ((opos u).filter fun p => decide (p ∉ (mkS Q).map sfr)).map w = ((opos u).filter fun p => decide (p ∉ (mkS Q).map sfr)).map fun x =>
          wM (mcls u F R x.1 x.2) * wD2 (dcls df dr x.1 x.2) * betN p q X ⟨mcls u F R x.1 x.2, dcls df dr x.1 x.2, (x.1 + x.2) % 2 == 0⟩ := by
        apply List.map_congr_left; intro x hx
        simp only [w]
        exact ite_eq_right (of_decide_eq_true (List.mem_filter.1 hx).2)
      rw [a]
      unfold wt62 ofl62
      rw [List.map_map, List.map_map]
      generalize (opos u).filter (fun p => decide (p ∉ (mkS Q).map sfr)) = l
      induction l with
      | nil => rfl
      | cons p l ih => simp only [List.map_cons, List.prod_cons, ih, Function.comp]; ac_rfl
    · exact prod_const _ _ _ fun x hx => ite_eq_left hx
  have h3 := ind_le X hq hpq (ofl62 u F R df dr ((mkS Q).map sfr))
  have h4 := len62 (F := F) (R := R) (df := df) (dr := dr) hm
  rw [h2] at h1
  generalize gA1 u F R (fun _ _ => e) (WC3 p q X df dr e) (codeQ K Q) = G at h1 ⊢
  generalize ((ofl62 u F R df dr ((mkS Q).map sfr)).map (betN p q X)).prod = A at h1 h3
  generalize ind X (ofl62 u F R df dr ((mkS Q).map sfr)) = j at h3 ⊢
  generalize EwB F R df dr e = E at h1 ⊢
  generalize wt62 (ofl62 u F R df dr ((mkS Q).map sfr)) = W at h1 ⊢
  generalize (ofl62 u F R df dr ((mkS Q).map sfr)).length = m at h3 h4
  generalize ((mkS Q).map sfr).length = k at h1 h4 ⊢
  rw [← h4] at h1 ⊢
  apply Nat.le_of_mul_le_mul_right (c := (p * q) ^ (m + k)) _ (Nat.pow_pos hpq0)
  calc E * (W * 512 ^ k) * j * p * (p * q) ^ (m + k) = E * W * (512 ^ k * (p * q) ^ k) * (j * p * (p * q) ^ m) := by rw [Nat.pow_add]; ac_rfl
    _ ≤ E * W * (512 ^ k * (p * q) ^ k) * (q * A) := Nat.mul_le_mul_left _ h3
    _ = q * (E * (W * A * (512 * (p * q)) ^ k)) := by rw [Nat.mul_pow 512 (p * q)]; generalize (p * q) ^ k = y; ac_rfl
    _ ≤ q * (G * (64 * (p * q)) ^ (m + k)) := Nat.mul_le_mul_left _ h1
    _ = q * G * 64 ^ (m + k) * (p * q) ^ (m + k) := by rw [Nat.mul_pow 64]; ac_rfl

theorem pairN3 {DK F R df dr p q z e K : Nat} {Fa B : Nat → Nat} {c : Nat → Nat → Nat → Nat → Nat} (hDK : 1 ≤ DK) (hdf : df < 8) (hdr : dr < 8)
    (hT : TabN2 (ktyp F R) (ktyp df dr) Fa B c) (hq : 0 < q) (hpq : q ≤ p) (hz : 2 ≤ z) (he : 0 < e) {au : Nat → Au} (hA : AuOK DK df dr au) {X YT YF U ρ : Nat}
    (hX : S (List.range 8) (fun s => VF7 (Hv (hF Fa c K)) (fun f => fileP F R df dr f (au f)) 8 ⟨0, 0, 0, 0⟩ 0 s) ≤ X)
    (hYT : S (List.range 8) (fun s => VF7 (Hv (hF (fun n => B n - Fa n) c K)) (fun f => fileQN F R df dr (fun _ _ => e) (WC3 p q true df dr e) f (au f)) 8 ⟨0, 0, 0, 0⟩ 0 s) ≤ YT)
    (hYF : S (List.range 8) (fun s => VF7 (Hv (hF (fun n => B n - Fa n) c K)) (fun f => fileQN F R df dr (fun _ _ => e) (WC3 p q false df dr e) f (au f)) 8 ⟨0, 0, 0, 0⟩ 0 s) ≤ YF)
    (hU : S (List.range 8) (fun s => VF7 (Hv (hF B c K)) (fileB2 F R df dr e z) 8 ⟨0, 0, 0, 0⟩ 0 s) ≤ U)
    (hρ : S (pats DK (qs df dr)) (fun Q0 => rT Q0.ty) ≤ ρ) :
    CardLE (PosP DK F R df dr) ((16 * p * z * EwB F R df dr e * X + 16 * q * z * EwP F R df dr * YT + 16 * q * z * EwP F R df dr * YF +
      6 * p * z ^ 2 * EwP F R df dr * (ρ * U)) / (1600 * 2 ^ 20 * 2 ^ K * p * z * EwP F R df dr * EwB F R df dr e)) := by
  have hE : 0 < EwB F R df dr e := PP_pos fun f r => by
    unfold eK7; split
    · decide
    · exact he
  have hEP := EwP_pos F R df dr
  have hD : 0 < 1600 * 2 ^ 20 * 2 ^ K * p * z * EwP F R df dr * EwB F R df dr e :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.two_pow_pos K)) (by omega)) (by omega)) hEP) hE
  have key := countP (DK := DK) (F := F) (R := R) hDK hdf hdr
    [⟨16 * p * z * EwB F R df dr e, fun Q0 u => gA1 u F R (cellE2 df dr) (ofW2 df dr) (codeQ (qs df dr) Q0), hF Fa c K, X⟩,
      ⟨16 * q * z * EwP F R df dr, fun Q0 u => gA1 u F R (fun _ _ => e) (WC3 p q true df dr e) (codeQ (qs df dr) Q0), hF (fun n => B n - Fa n) c K, YT⟩,
      ⟨16 * q * z * EwP F R df dr, fun Q0 u => gA1 u F R (fun _ _ => e) (WC3 p q false df dr e) (codeQ (qs df dr) Q0), hF (fun n => B n - Fa n) c K, YF⟩,
      ⟨6 * p * z ^ 2 * EwP F R df dr, fun _ u => gA1 u F R (fun _ _ => e) (fun f r => Wb2 e z (dcls df dr f r)) (fun _ _ => 0), hF B c K, ρ * U⟩] hD ?_ ?_
  · simp only [S_cons, S_nil, Nat.add_zero, ← Nat.add_assoc] at key; exact key
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact RunP.ofA hA hX
    · exact RunP.ofQ (WC3_g _ _ _ _ _ _) hA hYT
    · exact RunP.ofQ (WC3_g _ _ _ _ _ _) hA hYF
    · exact RunP.of1 (fun f r => Wb2_g _ _ _) hρ hU
  · intro b qq hb hqq
    obtain ⟨hn, hk, _⟩ := hb
    have hs := shp_board hn hk
    obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8⟩ := board_data hn hk
    have hmk : Mks (ub b) ((mkS qq).map sfr) := ⟨hqq.perm⟩
    have hlen := len62 (F := F) (R := R) (df := df) (dr := dr) hmk
    have hfc := few_col hk.hF hk.hR hk.hdf hk.hdr d6 d7 ((opos (ub b)).filter fun q => decide (q ∉ (mkS qq).map sfr)) List.filter_sublist
      (fun q => dcls df dr q.1 q.2) fun q hp c hc h => dcls_mcls (by
        rintro ⟨e1, e2⟩
        have := (mem_opos (List.mem_filter.1 hp).1).2.2
        rw [e1, e2] at this; exact d7 this) hc h
    have hce : Col6E ((df + dr) % 2 == 0) (ofl62 (ub b) F R df dr ((mkS qq).map sfr)) := by
      refine ⟨⟨(F + R) % 2 == 0, fun x hx => ?_⟩, hfc.2.d⟩
      obtain ⟨q, _, rfl⟩ := List.mem_map.1 hx
      exact ⟨fun h => col_g h, fun h => col_h (mcls_h h)⟩
    have hcol := mk_ok hqq.mem
    rw [sfr_qs hk.hdf hk.hdr] at hcol
    have hlen' : (ofl62 (ub b) F R df dr ((mkS qq).map sfr)).length + (mkL (qs df dr) qq).length = offs (ub b) 8 := by rw [mkL_len]; exact hlen
    have ht := hT qq.ty _ (mkL (qs df dr) qq) _ _ _ _ hfc.1 hce hcol
      (by show (ofl62 (ub b) F R df dr ((mkS qq).map sfr)).length + _ + _ + _ ≤ 30; rw [hlen']; exact d1) d2 d3 d4 d5
    change NN2 _ _ _ (ofl62 (ub b) F R df dr ((mkS qq).map sfr)) _ * 16 * 100 * 2 ^ 20 * 512 ^ (ofl62 (ub b) F R df dr ((mkS qq).map sfr)).length ≤
      (if badC (ofl62 (ub b) F R df dr ((mkS qq).map sfr)) = true then B ((ofl62 (ub b) F R df dr ((mkS qq).map sfr)).length + _)
        else Fa ((ofl62 (ub b) F R df dr ((mkS qq).map sfr)).length + _)) *
      c ((ofl62 (ub b) F R df dr ((mkS qq).map sfr)).length + _) _ _ _ * rT qq.ty * wt62 (ofl62 (ub b) F R df dr ((mkS qq).map sfr)) *
        (16 + 3 * bad6 (ofl62 (ub b) F R df dr ((mkS qq).map sfr))) at ht
    rw [hlen'] at ht
    simp only [S_cons, S_nil, Nat.add_zero]
    rw [d8, d8, d8]
    have b0 := gAP_ge (K := qs df dr) hs hmk
    have cT := gC3_ge (K := qs df dr) (e := e) (p := p) (q := q) true hs hmk hq hpq
    have cF := gC3_ge (K := qs df dr) (e := e) (p := p) (q := q) false hs hmk hq hpq
    have cU := gB2_ge (e := e) hs hmk (mkS_len qq) hz
    have hfb := facB_le2 (Fa (offs (ub b) 8)) (B (offs (ub b) 8)) (ofl62 (ub b) F R df dr ((mkS qq).map sfr))
    have e0 : ∀ φ : Nat → Nat, φ (offs (ub b) 8) * c (offs (ub b) 8) (pst (ub b) 8).a (pst (ub b) 8).b (pst (ub b) 8).f * 2 ^ K ≤
        8 ^ offs (ub b) 8 * hF φ c K (offs (ub b) 8) (pst (ub b) 8).a (pst (ub b) 8).b (pst (ub b) 8).f := fun φ => hF_ok φ c K _ _ _ _
    have h0 := e0 Fa; have h1 := e0 fun n => B n - Fa n; have h3 := e0 B
    generalize ((mkS qq).map sfr).length = kk at b0 cT cF cU hlen
    generalize ofl62 (ub b) F R df dr ((mkS qq).map sfr) = l at ht b0 cT cF cU hfb hlen ⊢
    generalize hw : wt62 l = w at ht b0 cT cF cU
    generalize ind true l = jT at cT hfb
    generalize ind false l = jF at cF hfb
    generalize bad6 l = y at ht cU hfb
    generalize (if badC l = true then B (offs (ub b) 8) else Fa (offs (ub b) 8)) = φ at ht hfb
    generalize Fa (offs (ub b) 8) = f0 at h0 h1 hfb
    generalize B (offs (ub b) 8) = f3 at h1 h3 hfb
    generalize f3 - f0 = f1 at h1 hfb
    generalize NN2 _ _ _ _ _ = x at ht ⊢
    generalize hF Fa c K _ _ _ _ = v0 at h0 ⊢
    generalize hF (fun n => B n - Fa n) c K _ _ _ _ = v1 at h1 ⊢
    generalize hF B c K _ _ _ _ = v3 at h3 ⊢
    generalize c _ _ _ _ = k at ht h0 h1 h3
    generalize gA1 (ub b) F R (cellE2 df dr) (ofW2 df dr) (codeQ (qs df dr) qq) = g0 at b0 ⊢
    generalize gA1 (ub b) F R (fun _ _ => e) (WC3 p q true df dr e) (codeQ (qs df dr) qq) = gT at cT ⊢
    generalize gA1 (ub b) F R (fun _ _ => e) (WC3 p q false df dr e) (codeQ (qs df dr) qq) = gF at cF ⊢
    generalize gA1 (ub b) F R (fun _ _ => e) (fun f r => Wb2 e z (dcls df dr f r)) (fun _ _ => 0) = gU at cU ⊢
    generalize EwP F R df dr = E0 at b0 ⊢
    generalize EwB F R df dr e = EB at cT cF cU ⊢
    generalize rT qq.ty = ρ' at ht ⊢
    generalize offs (ub b) 8 = n at b0 cT cF cU h0 h1 h3 hlen
    generalize l.length = m at ht hlen
    have hW : 512 ^ m * 512 ^ kk = 512 ^ n := by rw [← Nat.pow_add, hlen]
    have e8 : (512 : Nat) ^ n = 8 ^ n * 64 ^ n := by rw [← Nat.mul_pow]
    apply Nat.le_of_mul_le_mul_right (c := 512 ^ n) _ (Nat.pow_pos (by decide))
    calc x * (1600 * 2 ^ 20 * 2 ^ K * p * z * E0 * EB) * 512 ^ n = (x * 16 * 100 * 2 ^ 20 * 512 ^ m) * (512 ^ kk * 2 ^ K * p * z * E0 * EB) := by
          rw [← hW, show (1600 : Nat) = 16 * 100 from rfl]; ac_rfl
      _ ≤ (φ * k * ρ' * w * (16 + 3 * y)) * (512 ^ kk * 2 ^ K * p * z * E0 * EB) := Nat.mul_le_mul_right _ ht
      _ = (φ * (16 + 3 * y)) * (k * ρ' * w * (512 ^ kk * 2 ^ K * p * z * E0 * EB)) := by ac_rfl
      _ ≤ (16 * f0 + 16 * (f1 * jT) + 16 * (f1 * jF) + 3 * (f3 * y)) * (k * ρ' * w * (512 ^ kk * 2 ^ K * p * z * E0 * EB)) := Nat.mul_le_mul_right _ hfb
      _ = (f0 * k * 2 ^ K) * (16 * p * z * EB * ρ' * (E0 * (w * 512 ^ kk))) + (f1 * k * 2 ^ K) * (16 * z * E0 * ρ' * (EB * (w * 512 ^ kk) * jT * p)) +
          (f1 * k * 2 ^ K) * (16 * z * E0 * ρ' * (EB * (w * 512 ^ kk) * jF * p)) + (f3 * k * 2 ^ K) * (3 * p * E0 * ρ' * (EB * (w * 512 ^ kk) * y * z)) := by
          rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]
          congr 1
          · congr 1
            · congr 1 <;> ac_rfl
            · ac_rfl
          · ac_rfl
      _ ≤ (8 ^ n * v0) * (16 * p * z * EB * ρ' * (g0 * 64 ^ n)) + (8 ^ n * v1) * (16 * z * E0 * ρ' * (q * gT * 64 ^ n)) +
          (8 ^ n * v1) * (16 * z * E0 * ρ' * (q * gF * 64 ^ n)) + (8 ^ n * v3) * (3 * p * E0 * ρ' * (2 * z ^ 2 * gU * 64 ^ n)) :=
          Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul h0 (Nat.mul_le_mul_left _ b0)) (Nat.mul_le_mul h1 (Nat.mul_le_mul_left _ cT)))
            (Nat.mul_le_mul h1 (Nat.mul_le_mul_left _ cF))) (Nat.mul_le_mul h3 (Nat.mul_le_mul_left _ cU))
      _ = (16 * p * z * EB * (ρ' * (g0 * v0)) + (16 * q * z * E0 * (ρ' * (gT * v1)) + (16 * q * z * E0 * (ρ' * (gF * v1)) +
          6 * p * z ^ 2 * E0 * (ρ' * (gU * v3))))) * 512 ^ n := by
          rw [e8, show (6 : Nat) = 3 * 2 from rfl, ← Nat.add_assoc, ← Nat.add_assoc, Nat.add_mul, Nat.add_mul, Nat.add_mul]
          congr 1
          · congr 1
            · congr 1 <;> ac_rfl
            · ac_rfl
          · ac_rfl

theorem N3_pair {DK F R df dr p q z e K v ρ : Nat} {L LB : List (List (List Nat))} {g : Nat} {c : Nat → Nat → Nat → Nat → Nat} {au : Nat → Au}
    {X YT YF U : Nat} (hT : TabN2 (ktyp F R) (ktyp df dr) (facL L g (ktyp df dr)) (facL LB g (ktyp df dr)) c) (hA : AuOK DK df dr au)
    (hX : S (List.range 8) (fun s => VF7 (Hv (hF (facL L g (ktyp df dr)) c K)) (fun f => fileP F R df dr f (au f)) 8 ⟨0, 0, 0, 0⟩ 0 s) ≤ X)
    (hYT : S (List.range 8) (fun s => VF7 (Hv (hF (surL L LB g (ktyp df dr)) c K)) (fun f => fileQN F R df dr (fun _ _ => e) (WC3 p q true df dr e) f (au f))
      8 ⟨0, 0, 0, 0⟩ 0 s) ≤ YT)
    (hYF : S (List.range 8) (fun s => VF7 (Hv (hF (surL L LB g (ktyp df dr)) c K)) (fun f => fileQN F R df dr (fun _ _ => e) (WC3 p q false df dr e) f (au f))
      8 ⟨0, 0, 0, 0⟩ 0 s) ≤ YF)
    (hU : S (List.range 8) (fun s => VF7 (Hv (hF (facL LB g (ktyp df dr)) c K)) (fileB2 F R df dr e z) 8 ⟨0, 0, 0, 0⟩ 0 s) ≤ U)
    (hρ : S (pats DK (qs df dr)) (fun q => rT q.ty) ≤ ρ)
    (hs : (Nat.blt df 8 && Nat.blt dr 8 && Nat.ble 1 q && Nat.ble q p && Nat.ble 2 z && Nat.ble 1 e && Nat.ble 1 DK) = true)
    (hv : Nat.ble (16 * p * z * EwB F R df dr e * X + 16 * q * z * EwP F R df dr * YT + 16 * q * z * EwP F R df dr * YF +
      6 * p * z ^ 2 * EwP F R df dr * (ρ * U)) (v * (1600 * 2 ^ 20 * 2 ^ K * p * z * EwP F R df dr * EwB F R df dr e)) = true) :
    CardLE (PosP DK F R df dr) v := by
  simp only [Bool.and_eq_true] at hs
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hs
  exact (pairN3 (Nat.le_of_ble_eq_true h7) (Nat.le_of_ble_eq_true h1) (Nat.le_of_ble_eq_true h2) hT (Nat.le_of_ble_eq_true h3) (Nat.le_of_ble_eq_true h4)
    (Nat.le_of_ble_eq_true h5) (Nat.le_of_ble_eq_true h6) hA hX hYT hYF hU hρ).mono (fun _ h => h) (div_ble hv)

end Chess.R7
