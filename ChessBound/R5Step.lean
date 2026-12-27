import ChessBound.R5Vec
/-!
# One step: from the vector behind a file to the entry of a pawn state before it
-/

namespace Chess.R5
open Count

/-- Words of length `t`. -/
def Wd : Nat → List (List Bool)
  | 0 => [[]]
  | t + 1 => (Wd t).flatMap fun w => [w ++ [true], w ++ [false]]

/-- Words of length `j + 1 + t` with `true` after `j` letters. -/
def Wx (j : Nat) : Nat → List (List Bool)
  | 0 => (Wd j).map fun w => w ++ [true]
  | t + 1 => (Wx j t).flatMap fun w => [w ++ [true], w ++ [false]]

theorem Wd_ext : Ext Wd := by
  intro t f; simp only [Wd, S_flatMap, S_cons, S_nil, Nat.add_zero]

theorem Wx_ext : ExtW Wd Wx := by
  intro j
  refine ⟨?_, ?_⟩
  · intro t f; simp only [Wx, S_flatMap, S_cons, S_nil, Nat.add_zero]
  · intro f; simp only [Wx, S_map]

/-- Value of a file: `k` says whether `M`'s king stands on it. -/
def fileVal (k : Bool) (cs : List Cell) (Φ : List Bool → Nat → Nat) (i : Nat) : Nat :=
  if k then dOut (vc (fun w => dIn (Φ w)) cs []) i else vc Φ cs [] i

/-- Packed evaluation of a file. -/
def genF (M : Nat → Nat) (k : Bool) (cs : List Cell) (N : List Nat) (X : List (List Nat)) : Nat :=
  if k then pOut M (uF M cs (N.map (pIn M)) []) else uF M cs N X

/-- Growth of the digits in a file. -/
def fileGr (k : Bool) (cs : List Cell) : Nat := if k then 2 * grs cs else grs cs

/-- Checks on a file. -/
def fileOK (k : Bool) (cs : List Cell) (J u : Nat) : Bool :=
  cs.all Cell.ok && fits u cs J 6 && (!k || plain cs)

theorem dIn_mono {A B : Nat → Nat} (h : ∀ i, A i ≤ B i) (i : Nat) : dIn A i ≤ dIn B i := by
  unfold dIn; split
  · exact h _
  · exact Nat.le_refl _
theorem dOut_mono {A B : Nat → Nat} (h : ∀ i, A i ≤ B i) (i : Nat) : dOut A i ≤ dOut B i := by
  unfold dOut; split
  · exact Nat.add_le_add (h _) (h _)
  · exact Nat.le_refl _
theorem S_dIn {α : Type} (l : List α) (A : α → Nat → Nat) (i : Nat) :
    S l (fun a => dIn (A a) i) = dIn (fun j => S l fun a => A a j) i := by
  unfold dIn; split
  · rfl
  · exact S_zero l
theorem dIn_smul (e : Nat) (A : Nat → Nat) (i : Nat) : dIn (fun j => e * A j) i = e * dIn A i := by
  unfold dIn; split <;> simp
theorem dOut_smul (e : Nat) (A : Nat → Nat) (i : Nat) : dOut (fun j => e * A j) i = e * dOut A i := by
  unfold dOut; split <;> simp [Nat.mul_add]

theorem S_replicate {α : Type} (e : Nat) (a : α) (f : α → Nat) : S (List.replicate e a) f = e * f a := by
  induction e with
  | zero => simp
  | succ e ih => rw [List.replicate_succ, S_cons, ih, Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem dOp_smul (c : Cell) (e : Nat) (A B X : Nat → Nat) (i : Nat) :
    dOp c (fun j => e * A j) (fun j => e * B j) (fun j => e * X j) i = e * dOp c A B X i := by
  have := S_dOp (List.replicate e ()) c (fun _ => A) (fun _ => B) (fun _ => X) i
  simp only [S_replicate] at this
  exact this.symm

def smul (e : Nat) (F : List (Nat → Nat)) : List (Nat → Nat) := F.map fun f i => e * f i

theorem gF_smul (e : Nat) (cs : List Cell) (F : List (Nat → Nat)) (Y : List (List (Nat → Nat))) (i : Nat) :
    gF cs (smul e F) (Y.map (smul e)) i = e * gF cs F Y i := by
  induction cs generalizing F Y i with
  | nil => cases F <;> simp [gF, smul]
  | cons c cs ih =>
    simp only [gF]
    rw [← dOp_smul]
    congr 1
    · funext j; exact ih F Y j
    · funext j
      have := ih F.tail Y.tail j
      rw [← this]
      cases F <;> cases Y <;> rfl
    · funext j
      have := ih (Y.headD []) [] j
      rw [← this]
      cases Y <;> rfl

theorem smul_getD (e : Nat) (F : List (Nat → Nat)) (t i : Nat) :
    ((smul e F).getD t fun _ => 0) i = e * (F.getD t fun _ => 0) i := by
  unfold smul
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases F[t]? <;> simp

/-- Conditions on the data of a pawn state: `Φ` is the value of the files behind, `G` the digits of the vector, `e` the
common factor. -/
structure RowUp (Φ : List Bool → Nat → Nat) (G : Nat → Nat → Nat) (e : Nat) (R : Row) (J u : Nat) : Prop where
  N : ∀ t ≤ 6, ∀ i, S (Wd t) (fun w => Φ w i) ≤ e * smG G (R.N.getD t []) i
  X : ∀ j ≤ J, ∀ t ≤ u, ∀ i, S (Wx j t) (fun w => Φ w i) ≤ e * smG G ((R.X.getD j []).getD t []) i

/-- Sizes in the data of a pawn state. -/
structure RowSz {n : Nat} (V : P Nat n) (G : Nat → Nat → Nat) (p : Nat) (R : Row) : Prop where
  r : R.r ≤ 39
  N : ∀ t, S (R.N.getD t []) (fun y => y.1) ≤ min (2 ^ t) 64 ∧
    ∀ y ∈ R.N.getD t [], ∃ r' ≤ R.r, Bd r' (V.get y.2) (G y.2) p
  X : ∀ j t, S ((R.X.getD j []).getD t []) (fun y => y.1) ≤ min (2 ^ (j + t)) 64 ∧
    ∀ y ∈ (R.X.getD j []).getD t [], ∃ r' ≤ R.r, Bd r' (V.get y.2) (G y.2) p

theorem map_nil_getD {α β : Type} (f : α → β) (l : List (List α)) (t : Nat) :
    (l.map fun x => x.map f).getD t [] = (l.getD t []).map f := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[t]? <;> simp

theorem map_getD {α β : Type} (f : α → β) (l : List α) (t : Nat) (a : α) (b : β) (h : f a = b) :
    (l.map f).getD t b = f (l.getD t a) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[t]? <;> simp [h]

/-- Entry before the file. -/
def leafV (M : Nat → Nat) (k : Bool) (cs : List Cell) (s : Nat) {n : Nat} (V : P Nat n) (R : Row) : Nat :=
  rnd s (repT R.r) (genF M k cs (R.N.map (sm V)) (R.X.map fun l => l.map (sm V)))

/-- Number of bits by which the digits are bounded. -/
@[irreducible] def Pb : Nat := 114

theorem leafV_ok {M : Nat → Nat} (hM : MaskOK M) {k : Bool} {cs : List Cell} {J u s : Nat}
    (hc : fileOK k cs J u = true) (hs : fileGr k cs + 1 ≤ 2 ^ s) (hs' : s ≤ 60) {n : Nat} {V : P Nat n}
    {G : Nat → Nat → Nat} {R : Row} (hz : RowSz V G (2 ^ Pb) R) {Φ : List Bool → Nat → Nat} {e : Nat}
    (hu : RowUp Φ G e R J u) :
    ∃ g, Bd R.r (leafV M k cs s V R) g (2 ^ Pb) ∧ ∀ i, fileVal k cs Φ i ≤ e * 2 ^ s * g i := by
  simp only [fileOK, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hc
  obtain ⟨⟨hc1, hc2⟩, hc3⟩ := hc
  have hc1 : ∀ c ∈ cs, c.ok = true := fun c h => List.all_eq_true.1 hc1 c h
  have hW : (2 : Nat) ^ W = 2 ^ 60 * 2 ^ Pb * 4 := by
    rw [show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_add, ← Nat.pow_add]; congr 1; unfold W Pb; rfl
  have hs60 : (2 : Nat) ^ s ≤ 2 ^ 60 := Nat.pow_le_pow_right (by decide) hs'
  have hP : 1 ≤ 2 ^ Pb := Nat.two_pow_pos _
  have h60 : 2 ^ 60 ≤ 2 ^ 60 * 2 ^ Pb := Nat.le_mul_of_pos_right _ hP
  have hg0 : ∀ g, g + 1 ≤ 2 ^ s → g * 2 ^ Pb + 2 ^ s ≤ 2 ^ W ∧ g * 2 ^ Pb + 2 ^ s ≤ 2 ^ s * (2 ^ Pb + 1) ∧
      g * 2 ^ Pb < 2 ^ W := by
    intro g hg
    have h1 : g * 2 ^ Pb ≤ 2 ^ s * 2 ^ Pb := Nat.mul_le_mul_right _ (by omega)
    have h2 : 2 ^ s * 2 ^ Pb ≤ 2 ^ 60 * 2 ^ Pb := Nat.mul_le_mul_right _ hs60
    have h3 := Nat.two_pow_pos s
    refine ⟨by omega, ?_, by omega⟩
    rw [Nat.mul_add, Nat.mul_one]; omega
  have sm0 : sm V [] = 0 := rfl
  have smG0 : smG G [] = fun _ => 0 := rfl
  have hsm : ∀ (l : List (Nat × Nat)) (c : Nat), S l (fun y => y.1) ≤ min c 64 →
      (∀ y ∈ l, ∃ r' ≤ R.r, Bd r' (V.get y.2) (G y.2) (2 ^ Pb)) →
      Bd R.r (sm V l) (smG G l) (c * 2 ^ Pb) := by
    intro l c h1 h2
    refine (sm_bd hz.r V G l h2 h1 ?_).mono (Nat.mul_le_mul_right _ (Nat.min_le_left _ _))
    have : min c 64 * 2 ^ Pb ≤ 2 ^ 60 * 2 ^ Pb := Nat.mul_le_mul_right _
      (Nat.le_trans (Nat.min_le_right _ _) (by decide))
    omega
  have hNb : RowB R.r (R.N.map (sm V)) (R.N.map (smG G)) (2 ^ Pb) := by
    intro t
    rw [map_getD _ _ _ [] _ sm0, map_getD _ _ _ [] _ smG0]
    exact hsm _ _ (hz.N t).1 (hz.N t).2
  cases k with
  | false =>
    have hg := hg0 (grs cs) (by simpa [fileGr] using hs)
    have hXb : ∀ j, RowB R.r ((R.X.map fun l => l.map (sm V)).getD j [])
        ((R.X.map fun l => l.map (smG G)).getD j []) (2 ^ j * (2 * 2 ^ Pb)) := by
      intro j t
      rw [map_nil_getD (sm V), map_nil_getD (smG G),
        map_getD _ _ _ [] _ sm0, map_getD _ _ _ [] _ smG0]
      refine (hsm _ _ (hz.X j t).1 (hz.X j t).2).mono ?_
      rw [Nat.pow_add, show 2 ^ t * (2 ^ j * (2 * 2 ^ Pb)) = 2 * (2 ^ j * 2 ^ t * 2 ^ Pb) by ac_rfl]
      omega
    have h1 := uF_bd hM hz.r cs hc1 _ _ _ _ _ hNb hXb hg.2.2
    obtain ⟨g', h2, h3⟩ := rnd_bd (s := s) (p := 2 ^ Pb) (by unfold W; omega) h1 hg.1 hg.2.1
    refine ⟨g', by simpa only [leafV, genF, Bool.false_eq_true, ite_false, repT_eq R.r hz.r] using h2, fun i => ?_⟩
    have h4 := vc_le Φ cs u J 6 hc2 Wd Wd_ext Wx Wx_ext (smul e (R.N.map (smG G)))
      ((R.X.map fun l => l.map (smG G)).map (smul e)) (fun t ht i => by
        rw [smul_getD, map_getD _ _ _ [] _ smG0]; exact hu.N t ht i)
      (.inr fun j hj t ht i => by
        rw [show (smul e) = fun l => l.map (fun f i => e * f i) from rfl, map_nil_getD]
        show _ ≤ ((smul e _).getD t fun _ => 0) i
        rw [smul_getD, map_nil_getD,
          map_getD _ _ _ [] _ smG0]
        exact hu.X j hj t ht i) i
    rw [gF_smul] at h4
    have h5 := Nat.mul_le_mul_left e (h3 i)
    simp only [fileVal, Bool.false_eq_true, ite_false]
    rw [Nat.mul_assoc]
    refine Nat.le_trans ?_ (Nat.le_trans h4 h5)
    simp [Wd]
  | true =>
    have hpl : plain cs = true := by simpa using hc3
    have hg := hg0 (2 * grs cs) (by simpa [fileGr] using hs)
    have pIn0 : pIn M 0 = 0 := by
      unfold pIn
      show ((0 >>> _) &&& _) * _ = 0
      rw [Nat.zero_shiftRight, Nat.zero_and, Nat.zero_mul]
    have dIn0 : dIn (fun _ => 0) = fun _ => 0 := by funext i; simp [dIn]
    have hNb' : RowB R.r ((R.N.map (sm V)).map (pIn M)) ((R.N.map (smG G)).map dIn) (2 ^ Pb) := by
      intro t
      rw [map_getD _ _ _ 0 _ pIn0, map_getD _ _ _ (fun _ => 0) _ dIn0]
      exact pIn_bd hM (hNb t)
    have e2 : 2 * grs cs * 2 ^ Pb = grs cs * 2 ^ Pb + grs cs * 2 ^ Pb := by
      rw [Nat.mul_assoc, Nat.two_mul]
    rw [e2] at hg
    have h1 := pOut_bd hM (uF_bd hM hz.r cs hc1 _ [] _ [] _ hNb' (fun j t => by
      simpa using Bd.zero hz.r _) (by omega)) hg.2.2
    obtain ⟨g', h2, h3⟩ := rnd_bd (s := s) (p := 2 ^ Pb) (by unfold W; omega) h1 hg.1 hg.2.1
    refine ⟨g', by simpa only [leafV, genF, ite_true, repT_eq R.r hz.r] using h2, fun i => ?_⟩
    have h4 := fun i => vc_le_plain (fun w => dIn (Φ w)) cs hpl Wd Wd_ext
      (smul e ((R.N.map (smG G)).map dIn)) (([] : List (List (Nat → Nat))).map (smul e)) 6 (by
        have : ∀ (l : List Cell) (J n : Nat), plain l = true → fits u l J n = true → l.countP pawnCell ≤ n := by
          intro l
          induction l with
          | nil => intro _ _ _ _; exact Nat.zero_le _
          | cons c l ih =>
            intro J n hp hf
            unfold plain at hp
            rw [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hp
            simp only [fits, hp.1, Bool.false_eq_true, ite_false] at hf
            rw [List.countP_cons]
            by_cases hb : usesB c = true
            · rw [ite_eq_left hb] at hf
              simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hf
              have : (if pawnCell c = true then 1 else 0) ≤ 1 := by split <;> omega
              rcases hf.2 with h | h
              · omega
              · have := ih _ _ hp.2 h.2; omega
            · rw [ite_eq_right hb] at hf
              have h1 : pawnCell c = false := by simp [pawnCell, hp.1, hb]
              rw [h1]; exact ih _ _ hp.2 hf
        exact this cs J 6 hpl hc2) (fun t ht i => by
        rw [smul_getD, map_getD _ _ _ (fun _ => 0) _ dIn0, map_getD _ _ _ [] _ smG0, ← dIn_smul, S_dIn]
        exact dIn_mono (hu.N t ht) i) i
    simp only [fileVal, ite_true]
    refine Nat.le_trans (dOut_mono (B := fun i => e * gF cs ((R.N.map (smG G)).map dIn) [] i) (fun i => ?_) i) ?_
    · have := h4 i
      rw [gF_smul] at this
      simpa [Wd] using this
    · rw [dOut_smul, Nat.mul_assoc]
      exact Nat.mul_le_mul_left e (h3 i)

end Chess.R5
