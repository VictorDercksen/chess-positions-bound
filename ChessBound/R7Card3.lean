import ChessBound.R7Card2
/-!
# The number of boards of a pair of kings, two checkers: from two runs
-/

namespace Chess.R7
open Count R5 R6 DC

/-! ## Weights of a pattern -/

theorem code_one {K : Sq} {q : DC.Pat} {f r : Nat} (hf : f < 8) (hr : r < 8) : codeQ K q f r = 1 ↔ (f, r) ∈ (mkS q).map sfr := by
  have e : ∀ s : Sq, s.val = 8 * r + f ↔ (f, r) = sfr s := by
    intro s; unfold sfr
    constructor
    · intro h; apply Prod.ext <;> simp only <;> omega
    · intro h; have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h; simp only at h1 h2; omega
  unfold codeQ mkS
  dsimp only
  by_cases hx : q.x.val = 8 * r + f
  · rw [ite_eq_left hx]
    have hx := (e _).1 hx
    split <;> simp [hx]
  · rw [ite_eq_right hx]
    have hx' : ¬(f, r) = sfr q.x := fun h => hx ((e _).2 h)
    by_cases hy : q.y.val = 8 * r + f
    · rw [ite_eq_left hy]
      have hy := (e _).1 hy
      split
      · simp [hx']
      · simp [hy]
    · rw [ite_eq_right hy]
      have hy' : ¬(f, r) = sfr q.y := fun h => hy ((e _).2 h)
      constructor
      · intro h; split at h <;> cases h
      · intro h; split at h <;> simp [hx', hy'] at h

theorem ofW2_ge (df dr f r : Nat) (m : Fl) : cellE2 df dr f r * (wM m * wD2 (dcls df dr f r)) ≤ ofW2 df dr f r m * 64 := by
  unfold ofW2 cellE2
  cases dcls df dr f r <;> cases m <;> decide

def EwP (F R df dr : Nat) : Nat := R5.PP (eK7 (cellE2 df dr) F R df dr)

theorem EwP_pos (F R df dr : Nat) : 0 < EwP F R df dr := PP_pos fun f r => by
  unfold eK7; split
  · decide
  · unfold cellE2; split <;> decide

/-- Weight of an officer times 512, marked ones have weight 1. -/
def wmk (u : Nat → Nat → Sh) (F R df dr : Nat) (mks : List (Nat × Nat)) (p : Nat × Nat) : Nat :=
  if p ∈ mks then 512 else wM (mcls u F R p.1 p.2) * wD2 (dcls df dr p.1 p.2)

theorem prod_perm {l l' : List Nat} (h : l.Perm l') : l.prod = l'.prod := by
  induction h with
  | nil => rfl
  | cons a _ ih => rw [List.prod_cons, List.prod_cons, ih]
  | swap a b l => simp only [List.prod_cons]; ac_rfl
  | trans _ _ h1 h2 => exact h1.trans h2

theorem prod_const (l : List (Nat × Nat)) (g : Nat × Nat → Nat) (c : Nat) (h : ∀ p ∈ l, g p = c) : (l.map g).prod = c ^ l.length := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [List.map_cons, List.prod_cons, h p List.mem_cons_self, ih fun q hq => h q (List.mem_cons_of_mem _ hq), List.length_cons, Nat.pow_succ, Nat.mul_comm]

theorem prod_le (l : List (Nat × Nat)) (g g' : Nat × Nat → Nat) (h : ∀ p ∈ l, g p ≤ g' p) : (l.map g).prod ≤ (l.map g').prod := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons p l ih =>
    simp only [List.map_cons, List.prod_cons]
    exact Nat.mul_le_mul (h p List.mem_cons_self) (ih fun q hq => h q (List.mem_cons_of_mem _ hq))

/-- The officers of a shape: marked ones `mks` and the other ones. -/
structure Mks (u : Nat → Nat → Sh) (mks : List (Nat × Nat)) : Prop where
  perm : ((opos u).filter (fun p => decide (p ∉ mks)) ++ mks).Perm (opos u)

section
variable {u : Nat → Nat → Sh} {F R df dr : Nat} {mks : List (Nat × Nat)}

theorem wmk_prod (hm : Mks u mks) : ((opos u).map (wmk u F R df dr mks)).prod = wt62 (ofl62 u F R df dr mks) * 512 ^ mks.length := by
  rw [← prod_perm (hm.perm.map (wmk u F R df dr mks)), List.map_append, List.prod_append]
  congr 1
  · unfold wt62 ofl62
    rw [List.map_map]
    congr 1
    apply List.map_congr_left; intro p hp
    have := of_decide_eq_true (List.mem_filter.1 hp).2
    unfold wmk; rw [ite_eq_right this]; rfl
  · exact prod_const _ _ _ fun p hp => ite_eq_left hp

theorem len62 (hm : Mks u mks) : (ofl62 u F R df dr mks).length + mks.length = offs u 8 := by
  have := hm.perm.length_eq
  rw [List.length_append] at this
  unfold ofl62; rw [List.length_map, this, length_opos]

theorem gAP_ge {q : DC.Pat} {K : Sq} (h : Shp u F R df dr) (hm : Mks u ((mkS q).map sfr)) :
    EwP F R df dr * (wt62 (ofl62 u F R df dr ((mkS q).map sfr)) * 512 ^ ((mkS q).map sfr).length) ≤
      gA1 u F R (cellE2 df dr) (ofW2 df dr) (codeQ K q) * 64 ^ offs u 8 := by
  rw [← wmk_prod hm]
  refine PP_ge (g := gw1 u F R (cellE2 df dr) (ofW2 df dr) (codeQ K q)) fun f hf r hr => ?_
  by_cases hc : codeQ K q f r = 1
  · have hmem := (code_one hf hr).1 hc
    have hu : u f r = .m := by
      have : (f, r) ∈ opos u := hm.perm.subset (List.mem_append_right _ hmem)
      exact (mem_opos this).2.2
    have e0 : gw1 u F R (cellE2 df dr) (ofW2 df dr) (codeQ K q) f r = 8 * cellE2 df dr f r := by unfold gw1; exact ite_eq_left hc
    have hk : ¬((f = F ∧ r = R) ∨ (f = df ∧ r = dr)) := by
      rintro (h1 | h1)
      · rw [(h.king f hf r hr).2 h1] at hu; cases hu
      · rw [(h.other f hf r hr).2 h1] at hu; cases hu
    rw [e0]
    unfold eK7 wmk
    rw [ite_eq_right hk, ite_eq_left hu, ite_eq_left hmem]
    simp only [R5.mm, hu, ite_true, Nat.pow_one]; omega
  · have e0 : gw1 u F R (cellE2 df dr) (ofW2 df dr) (codeQ K q) f r = gwt u F R f r (cellE2 df dr f r) (ofW2 df dr f r) := by
      unfold gw1; exact ite_eq_right hc
    rw [e0]
    refine gwt_ge h hf hr fun _ => ?_
    unfold wmk
    rw [ite_eq_right fun h => hc ((code_one hf hr).2 h)]
    exact ofW2_ge _ _ _ _ _

/-- Weight of an officer in the run for the bad shapes. -/
def Wb2 (e z : Nat) (d m : Fl) : Nat := (e * (wM m * wD2 d * bet7 z m d) + (64 * z - 1)) / (64 * z)
theorem Wb2_g (e z : Nat) (d : Fl) : Wb2 e z d .g = Wb2 e z d .o := by cases d <;> rfl

def fileB2 (F R df dr e z : Nat) : Nat → Fr := file1 F R df dr (fun _ _ => e) (fun f r => Wb2 e z (dcls df dr f r)) (fun _ _ => 0)

theorem gB2_ge {e z : Nat} (h : Shp u F R df dr) (hm : Mks u mks) (hl : mks.length ≤ 2) (hz : 2 ≤ z) :
    EwB F R df dr e * (wt62 (ofl62 u F R df dr mks) * 512 ^ mks.length) * bad6 (ofl62 u F R df dr mks) * z ≤
      2 * z ^ 2 * gA1 u F R (fun _ _ => e) (fun f r => Wb2 e z (dcls df dr f r)) (fun _ _ => 0) * 64 ^ offs u 8 := by
  let w := fun p : Nat × Nat => wM (mcls u F R p.1 p.2) * wD2 (dcls df dr p.1 p.2) * bet7 z (mcls u F R p.1 p.2) (dcls df dr p.1 p.2)
  have h1 : EwB F R df dr e * ((opos u).map w).prod ≤
      gA1 u F R (fun _ _ => e) (fun f r => Wb2 e z (dcls df dr f r)) (fun _ _ => 0) * (64 * z) ^ offs u 8 := by
    refine PP_ge (g := gw1 u F R (fun _ _ => e) (fun f r => Wb2 e z (dcls df dr f r)) (fun _ _ => 0)) fun f hf r hr => ?_
    have e0 : gw1 u F R (fun _ _ => e) (fun f r => Wb2 e z (dcls df dr f r)) (fun _ _ => 0) f r = gwt u F R f r e (Wb2 e z (dcls df dr f r)) := by
      unfold gw1; exact ite_eq_right (fun h => by cases h)
    rw [e0]
    exact gwt_ge h hf hr fun _ => ceil_ge _ (by omega : 0 < 64 * z)
  have h2 : (wt62 (ofl62 u F R df dr mks) * 512 ^ mks.length) * ((ofl62 u F R df dr mks).map fun x => bet7 z x.m x.d).prod ≤ ((opos u).map w).prod := by
    rw [← prod_perm (hm.perm.map w), List.map_append, List.prod_append]
    have a : wt62 (ofl62 u F R df dr mks) * ((ofl62 u F R df dr mks).map fun x => bet7 z x.m x.d).prod =
        (((opos u).filter fun p => decide (p ∉ mks)).map w).prod := by
      unfold wt62 ofl62
      rw [List.map_map, List.map_map]
      generalize (opos u).filter (fun p => decide (p ∉ mks)) = l
      induction l with
      | nil => rfl
      | cons p l ih => simp only [List.map_cons, List.prod_cons, ← ih, Function.comp, w]; ac_rfl
    have b : 512 ^ mks.length ≤ (mks.map w).prod := by
      rw [← prod_const mks (fun _ => 512) 512 fun _ _ => rfl]
      refine prod_le _ _ _ fun p _ => ?_
      simp only [w]
      have hzz : 4 ≤ z * z := Nat.mul_le_mul hz hz
      generalize mcls u F R p.1 p.2 = m
      generalize dcls df dr p.1 p.2 = d
      cases m <;> cases d <;> simp only [wM, wD2, bet7] <;> omega
    calc _ = wt62 (ofl62 u F R df dr mks) * ((ofl62 u F R df dr mks).map fun x => bet7 z x.m x.d).prod * 512 ^ mks.length := by ac_rfl
      _ ≤ _ := by rw [a]; exact Nat.mul_le_mul_left _ b
  have h3 := bad_le hz (ofl62 u F R df dr mks)
  have h4 := len62 (F := F) (R := R) (df := df) (dr := dr) hm
  generalize gA1 u F R (fun _ _ => e) (fun f r => Wb2 e z (dcls df dr f r)) (fun _ _ => 0) = G at h1 ⊢
  generalize ((ofl62 u F R df dr mks).map fun x => bet7 z x.m x.d).prod = A at h2 h3
  generalize bad6 (ofl62 u F R df dr mks) = B at h3 ⊢
  generalize EwB F R df dr e = E at h1 ⊢
  generalize wt62 (ofl62 u F R df dr mks) * 512 ^ mks.length = W at h2 ⊢
  generalize ((opos u).map w).prod = V at h1 h2
  generalize (ofl62 u F R df dr mks).length = k at h3 h4
  have hz0 : 0 < z ^ k := Nat.pow_pos (by omega)
  have h5 : z ^ offs u 8 ≤ z ^ k * z ^ 2 := by
    rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
  apply Nat.le_of_mul_le_mul_right (c := z ^ k) _ hz0
  calc E * W * B * z * z ^ k = E * W * (B * z ^ (k + 1)) := by rw [Nat.pow_succ]; ac_rfl
    _ ≤ E * W * (2 * A) := Nat.mul_le_mul_left _ h3
    _ = 2 * (E * (W * A)) := by ac_rfl
    _ ≤ 2 * (E * V) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2)
    _ ≤ 2 * (G * (64 * z) ^ offs u 8) := Nat.mul_le_mul_left _ h1
    _ = 2 * G * 64 ^ offs u 8 * z ^ offs u 8 := by rw [Nat.mul_pow]; ac_rfl
    _ ≤ 2 * G * 64 ^ offs u 8 * (z ^ k * z ^ 2) := Nat.mul_le_mul_left _ h5
    _ = 2 * z ^ 2 * G * 64 ^ offs u 8 * z ^ k := by ac_rfl
end

/-! ## One shape -/

/-- The table for one pair of types of the kings and two marked men. -/
def TabS2 (tm td : Nat) (C : Nat → Nat → Nat → Nat → Nat) : Prop := ∀ (ty : DC.PTy) (l : List Of) (mk : List Mark) (c : Bool) (a b f : Nat),
  Few6 tm td l → Col6 c l → MkOK ty c mk → l.length + mk.length + a + b ≤ 30 → a ≤ 8 → b ≤ 8 → f ≤ a → f ≤ b →
  NN2 a b f l mk * 16 * 100 * 2 ^ 20 * 512 ^ l.length ≤ C (l.length + mk.length) a b f * rT ty * wt62 l * (16 + 3 * bad6 l)

theorem mkL_len (K : Sq) (q : DC.Pat) : (mkL K q).length = ((mkS q).map sfr).length := by unfold mkL mkK mkS; split <;> rfl
theorem mkS_len (q : DC.Pat) : ((mkS q).map sfr).length ≤ 2 := by unfold mkS; split <;> simp

theorem shapeP {DK F R df dr e z : Nat} {C h : Nat → Nat → Nat → Nat → Nat} {Z : Nat} (hT : TabS2 (ktyp F R) (ktyp df dr) C) (hE : EndOK C h Z)
    (hz : 2 ≤ z) {b : Board} (hn : Nrm b) (hk : Kg b F R df dr) {q : DC.Pat} (hq : Shw DK b (qs df dr) q) :
    NN2 (pst (ub b) 8).a (pst (ub b) 8).b (pst (ub b) 8).f (ofl62 (ub b) F R df dr ((mkS q).map sfr)) (mkL (qs df dr) q) *
        (1600 * 2 ^ 20 * Z * z * EwP F R df dr * EwB F R df dr e) ≤
      16 * z * EwB F R df dr e * (rT q.ty * (gA1 (ub b) F R (cellE2 df dr) (ofW2 df dr) (codeQ (qs df dr) q) * Hv h (pst (ub b) 8) (Bix (ub b) F R 8))) +
      6 * z ^ 2 * EwP F R df dr * (rT q.ty * (gA1 (ub b) F R (fun _ _ => e) (fun f r => Wb2 e z (dcls df dr f r)) (fun _ _ => 0) *
        Hv h (pst (ub b) 8) (Bix (ub b) F R 8))) := by
  have hs := shp_board hn hk
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8⟩ := board_data hn hk
  have hmk : Mks (ub b) ((mkS q).map sfr) := ⟨hq.perm⟩
  have hlen := len62 (F := F) (R := R) (df := df) (dr := dr) hmk
  have hfc := few_col hk.hF hk.hR hk.hdf hk.hdr d6 d7 ((opos (ub b)).filter fun p => decide (p ∉ (mkS q).map sfr)) List.filter_sublist
    (fun p => dcls df dr p.1 p.2) fun p hp c hc h => dcls_mcls (by
      rintro ⟨e1, e2⟩
      have := (mem_opos (List.mem_filter.1 hp).1).2.2
      rw [e1, e2] at this; exact d7 this) hc h
  have hcol := mk_ok hq.mem
  rw [sfr_qs hk.hdf hk.hdr] at hcol
  have hlen' : (ofl62 (ub b) F R df dr ((mkS q).map sfr)).length + (mkL (qs df dr) q).length = offs (ub b) 8 := by rw [mkL_len]; exact hlen
  have ht := hT q.ty _ (mkL (qs df dr) q) _ _ _ _ hfc.1 hfc.2 hcol
    (by show (ofl62 (ub b) F R df dr ((mkS q).map sfr)).length + _ + _ + _ ≤ 30; rw [hlen']; exact d1) d2 d3 d4 d5
  change NN2 _ _ _ (ofl62 (ub b) F R df dr ((mkS q).map sfr)) _ * 16 * 100 * 2 ^ 20 * 512 ^ (ofl62 (ub b) F R df dr ((mkS q).map sfr)).length ≤
    C ((ofl62 (ub b) F R df dr ((mkS q).map sfr)).length + _) _ _ _ * rT q.ty * wt62 (ofl62 (ub b) F R df dr ((mkS q).map sfr)) *
      (16 + 3 * bad6 (ofl62 (ub b) F R df dr ((mkS q).map sfr))) at ht
  rw [hlen'] at ht
  rw [d8]
  have h1 := gAP_ge (K := qs df dr) hs hmk
  have h2 := gB2_ge (e := e) hs hmk (mkS_len q) hz
  have h3 := hE (offs (ub b) 8) (pst (ub b) 8).a (pst (ub b) 8).b (pst (ub b) 8).f
  generalize gA1 (ub b) F R (cellE2 df dr) (ofW2 df dr) (codeQ (qs df dr) q) = G at h1 ⊢
  generalize gA1 (ub b) F R (fun _ _ => e) (fun f r => Wb2 e z (dcls df dr f r)) (fun _ _ => 0) = B at h2 ⊢
  generalize EwP F R df dr = E at h1 ⊢
  generalize EwB F R df dr e = E' at h2 ⊢
  generalize bad6 (ofl62 (ub b) F R df dr ((mkS q).map sfr)) = y at ht h2
  generalize NN2 _ _ _ _ _ = x at ht ⊢
  generalize C _ _ _ _ = c at ht h3
  generalize h _ _ _ _ = v at h3 ⊢
  generalize rT q.ty = r at ht ⊢
  generalize offs (ub b) 8 = n at h1 h2 h3 hlen
  generalize ((mkS q).map sfr).length = k at h1 h2 hlen
  generalize (ofl62 (ub b) F R df dr ((mkS q).map sfr)).length = m at ht hlen
  have hW : 512 ^ m * 512 ^ k = 512 ^ n := by rw [← Nat.pow_add, hlen]
  generalize wt62 (ofl62 (ub b) F R df dr ((mkS q).map sfr)) = w at ht h1 h2
  apply Nat.le_of_mul_le_mul_right (c := 512 ^ n) _ (Nat.pow_pos (by decide))
  have e8 : (512 : Nat) ^ n = 8 ^ n * 64 ^ n := by rw [← Nat.mul_pow]
  calc x * (1600 * 2 ^ 20 * Z * z * E * E') * 512 ^ n = (x * 16 * 100 * 2 ^ 20 * 512 ^ m) * (512 ^ k * Z * z * E * E') := by
        rw [← hW, show (1600 : Nat) = 16 * 100 from rfl]; ac_rfl
    _ ≤ (c * r * w * (16 + 3 * y)) * (512 ^ k * Z * z * E * E') := Nat.mul_le_mul_right _ ht
    _ = (c * Z) * (16 * z * E' * r * (E * (w * 512 ^ k)) + 3 * E * r * (E' * (w * 512 ^ k) * y * z)) := by
        rw [Nat.mul_add, Nat.add_mul, Nat.mul_add]; congr 1 <;> ac_rfl
    _ ≤ (8 ^ n * v) * (16 * z * E' * r * (G * 64 ^ n) + 3 * E * r * (2 * z ^ 2 * B * 64 ^ n)) :=
        Nat.mul_le_mul h3 (Nat.add_le_add (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_left _ h2))
    _ = (16 * z * E' * (r * (G * v)) + 6 * z ^ 2 * E * (r * (B * v))) * 512 ^ n := by
        rw [e8, Nat.mul_add, Nat.add_mul, show (6 : Nat) = 3 * 2 from rfl]; congr 1 <;> ac_rfl

/-! ## The automaton contains the patterns -/

/-- Forced contents of all files. -/
def rowsQ (K : Sq) (q : DC.Pat) : List (List Nat) := (List.range 8).map fun f => (List.range 8).map fun r => codeQ K q f r

/-- Takes `r` times `c` out of a list. -/
def takeR (r : Nat) (c : List (List Nat)) : List (Nat × List (List Nat)) → Option (List (Nat × List (List Nat)))
  | [] => none
  | y :: l => if y.2 = c ∧ r ≤ y.1 then some ((y.1 - r, c) :: l) else (takeR r c l).map (y :: ·)

/-- The list `l` is contained in `l'`. -/
def covB : List (Nat × List (List Nat)) → List (Nat × List (List Nat)) → Bool
  | [], _ => true
  | x :: l, l' => match takeR x.1 x.2 l' with | some l'' => covB l l'' | none => false

theorem takeR_ok {r : Nat} {c : List (List Nat)} {l l' : List (Nat × List (List Nat))} (h : takeR r c l = some l') (φ : List (List Nat) → Nat) :
    S l (fun y => y.1 * φ y.2) = r * φ c + S l' fun y => y.1 * φ y.2 := by
  induction l generalizing l' with
  | nil => cases h
  | cons y l ih =>
    unfold takeR at h
    split at h
    · rename_i h1
      injection h with h; subst h
      simp only [S_cons, h1.1]
      rw [← Nat.add_assoc, ← Nat.add_mul]
      congr 2; omega
    · rw [Option.map_eq_some_iff] at h
      obtain ⟨l1, h1, rfl⟩ := h
      simp only [S_cons]; rw [ih h1]; omega

theorem covB_ok {l l' : List (Nat × List (List Nat))} (h : covB l l' = true) (φ : List (List Nat) → Nat) :
    S l (fun y => y.1 * φ y.2) ≤ S l' fun y => y.1 * φ y.2 := by
  induction l generalizing l' with
  | nil => exact Nat.zero_le _
  | cons x l ih =>
    unfold covB at h
    split at h
    · rename_i l1 h1
      rw [S_cons, takeR_ok h1 φ]
      exact Nat.add_le_add_left (ih h) _
    · cases h

/-- The automaton of a king's square. -/
def AuOK (DK df dr : Nat) (au : Nat → Au) : Prop :=
  covB ((pats DK (qs df dr)).map fun q => (rT q.ty, rowsQ (qs df dr) q)) (runs au 8 0) = true

theorem file1_code {F R df dr : Nat} (K : Sq) (q : DC.Pat) {f : Nat} (hf : f < 8) :
    file1 F R df dr (cellE2 df dr) (ofW2 df dr) (codeQ K q) f = fileC F R df dr 8 (rowsQ K q) f := by
  unfold fileC file1
  have : ∀ r < 8, ((rowsQ K q).getD (f + 8 - 8) []).getD r 0 = codeQ K q f r := by
    intro r hr
    unfold rowsQ
    rw [Nat.add_sub_cancel, getD_range_map _ _ hf, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hr]; rfl
  simp only [Fr.mk.injEq, true_and, and_true]
  apply List.map_congr_left; intro r hr
  rw [this r (List.mem_range.1 hr)]

theorem auto_ge {DK F R df dr : Nat} {au : Nat → Au} (h : AuOK DK df dr au) (H : PS → Nat → Nat) (s : Nat) :
    S (pats DK (qs df dr)) (fun q => rT q.ty * VF7 H (file1 F R df dr (cellE2 df dr) (ofW2 df dr) (codeQ (qs df dr) q)) 8 ⟨0, 0, 0, 0⟩ 0 s) ≤
      VF7 H (fun f => fileP F R df dr f (au f)) 8 ⟨0, 0, 0, 0⟩ 0 s := by
  refine Nat.le_trans ?_ (VF7_runs F R df dr H au 8 (Nat.le_refl _) ⟨0, 0, 0, 0⟩ 0 s)
  refine Nat.le_trans (Nat.le_of_eq ?_) (covB_ok h fun c => VF7 H (fileC F R df dr 8 c) 8 ⟨0, 0, 0, 0⟩ 0 s)
  rw [S_map]
  apply S_congr; intro q _
  dsimp only
  rw [VF7_congr H _ (fileC F R df dr 8 (rowsQ (qs df dr) q)) 8 fun d hd => file1_code _ _ (by omega)]

/-! ## The count -/

/-- Boards in normal form with the kings on these squares and a double check pattern. -/
def PosP (DK F R df dr : Nat) (b : Board) : Prop := Nrm b ∧ Kg b F R df dr ∧ Two DK .white b

theorem posP_shw {DK F R df dr : Nat} {b : Board} (h : PosP DK F R df dr b) : ∃ q, Shw DK b (qs df dr) q := by
  obtain ⟨_, hk, h2⟩ := h
  obtain ⟨q, h3, h4, h5, h6, h7⟩ := h2 _ hk.bk
  exact ⟨q, h3, h4, h5, h6, h7⟩

theorem ofl62_congr {F R df dr : Nat} {u v : Nat → Nat → Sh} (e : ∀ f < 8, ∀ r < 8, u f r = v f r) (hF : F < 8) (hR : R < 8) (mks : List (Nat × Nat)) :
    ofl62 u F R df dr mks = ofl62 v F R df dr mks := by
  unfold ofl62
  rw [opos_congr e]
  apply List.map_congr_left
  intro p hp
  have := mem_opos (List.mem_filter.1 hp).1
  rw [mcls_congr e hF hR this.1 this.2.1]

theorem code_inj2 {DK : Nat} {b b' : Board} {K : Sq} {q : DC.Pat} (hq : Shw DK b K q) (hq' : Shw DK b' K q) (h1 : cols (ub b) = cols (ub b'))
    (h2 : tau2 b q = tau2 b' q) (h3 : kap b q = kap b' q) : b = b' := by
  have hu : ∀ f < 8, ∀ r < 8, ub b f r = ub b' f r := by
    intro f hf r hr; rw [← ofCols_eq (ub b) hf hr, h1, ofCols_eq (ub b') hf hr]
  funext s
  obtain ⟨f, hf, r, hr, rfl⟩ := qs_surj s
  have h4 := hu f hf r hr
  by_cases hm : ub b' f r = .m
  · have hp : (f, r) ∈ opos (ub b') := by
      unfold opos
      simp only [List.mem_flatMap, List.mem_filterMap, List.mem_range]
      exact ⟨f, hf, r, hr, by rw [ite_eq_left hm]⟩
    have a1 := (pcAt_mem (p := (f, r)) (h4.trans hm)).1
    have a2 := (pcAt_mem (p := (f, r)) hm).1
    simp only at a1 a2
    rw [a1, a2]
    by_cases hk : (f, r) ∈ (mkS q).map sfr
    · obtain ⟨s, hs, hs'⟩ := List.mem_map.1 hk
      have h5 := List.map_inj_left.1 h3 s hs
      obtain ⟨_, kd, _, c1⟩ := hq.mks_mem s hs
      obtain ⟨_, kd', _, c2⟩ := hq'.mks_mem s hs
      rw [hs'] at h5 c1 c2
      rw [c1, c2] at h5 ⊢
      simp only at h5; rw [h5]
    · unfold tau2 at h2
      rw [opos_congr hu] at h2
      have := List.map_inj_left.1 h2 (f, r) (List.mem_filter.2 ⟨hp, by simpa using hk⟩)
      rw [this]
  · exact shOf_cases h4 hm

theorem pairP {DK F R df dr e z : Nat} {C h : Nat → Nat → Nat → Nat → Nat} {Z : Nat} (hDK : 1 ≤ DK) (hdf : df < 8) (hdr : dr < 8)
    (hT : TabS2 (ktyp F R) (ktyp df dr) C) (hE : EndOK C h Z) (hz : 2 ≤ z) (he : 0 < e) (hZ : 0 < Z) {au : Nat → Au} (hA : AuOK DK df dr au) {X Y ρ : Nat}
    (hX : S (List.range 8) (fun s => VF7 (Hv h) (fun f => fileP F R df dr f (au f)) 8 ⟨0, 0, 0, 0⟩ 0 s) ≤ X)
    (hY : S (List.range 8) (fun s => VF7 (Hv h) (fileB2 F R df dr e z) 8 ⟨0, 0, 0, 0⟩ 0 s) ≤ Y)
    (hρ : S (pats DK (qs df dr)) (fun q => rT q.ty) ≤ ρ) :
    CardLE (PosP DK F R df dr) ((16 * z * EwB F R df dr e * X + 6 * z ^ 2 * EwP F R df dr * (ρ * Y)) /
      (1600 * 2 ^ 20 * Z * z * EwP F R df dr * EwB F R df dr e)) := by
  classical
  let K := qs df dr
  let D := 1600 * 2 ^ 20 * Z * z * EwP F R df dr * EwB F R df dr e
  have hD : 0 < D := by
    have p2 : 0 < EwB F R df dr e := PP_pos fun f r => by
      unfold eK7; split
      · decide
      · exact he
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hZ) (by omega)) (EwP_pos _ _ _ _)) p2
  -- a pattern for every board
  let qb : Board → DC.Pat := fun b => if hb : PosP DK F R df dr b then (posP_shw hb).choose else ⟨.kO, 0, 0⟩
  have hqb : ∀ b, PosP DK F R df dr b → Shw DK b K (qb b) := by
    intro b hb; simp only [qb, hb, dite_true]; exact (posP_shw hb).choose_spec
  let valid : DC.Pat → List (List Sh) → Bool := fun q l => decide (∃ b, PosP DK F R df dr b ∧ Shw DK b K q ∧ cols (ub b) = l)
  let ol : DC.Pat → List (List Sh) → List Of := fun q l => ofl62 (ofCols l) F R df dr ((mkS q).map sfr)
  let ok : DC.Pat → List (List Sh) → List Piece → List Kind → Bool := fun q l τ κ =>
    okZ (pst (ofCols l) 8).a (pst (ofCols l) 8).b (pst (ofCols l) 8).f
      ((ol q l).zip τ ++ ((mkL K q).zip κ).map fun y => (⟨.n, .n, y.1.2⟩, ⟨.white, y.2⟩))
  let L : List (DC.Pat × List (List Sh) × List Piece × List Kind) := (pats DK K).flatMap fun q => (pi (List.replicate 8 Cols)).flatMap fun l =>
    (pi ((ol q l).map fun _ => Lt)).flatMap fun τ => (pi ((mkL K q).map (·.1))).map fun κ => (q, l, τ, κ)
  have hcols : ∀ (b : Board) (q : DC.Pat), PosP DK F R df dr b → pst (ofCols (cols (ub b))) 8 = pst (ub b) 8 ∧
      ol q (cols (ub b)) = ofl62 (ub b) F R df dr ((mkS q).map sfr) := fun b q hb =>
    ⟨pst_congr (fun f hf r hr => ofCols_eq _ hf hr) 8 (Nat.le_refl _),
      ofl62_congr (fun f hf r hr => ofCols_eq _ hf hr) hb.2.1.hF hb.2.1.hR _⟩
  have h1 : CardLE (PosP DK F R df dr) (S L fun x => if (valid x.1 x.2.1 && ok x.1 x.2.1 x.2.2.1 x.2.2.2) = true then 1 else 0) := by
    refine CardLE.of_list L (fun b => (qb b, cols (ub b), tau2 b (qb b), kap b (qb b))) (fun x => valid x.1 x.2.1 && ok x.1 x.2.1 x.2.2.1 x.2.2.2) ?_ ?_
    · intro x y hx hy hxy
      have e1 : qb x = qb y := congrArg Prod.fst hxy
      have e2 : cols (ub x) = cols (ub y) := congrArg (fun z => z.2.1) hxy
      have e3 : tau2 x (qb x) = tau2 y (qb y) := congrArg (fun z => z.2.2.1) hxy
      have e4 : kap x (qb x) = kap y (qb y) := congrArg (fun z => z.2.2.2) hxy
      have hx' := hqb x hx
      rw [e1] at hx' e3 e4
      exact code_inj2 hx' (hqb y hy) e2 e3 e4
    · intro b hb
      have hs := hqb b hb
      obtain ⟨e1, e2⟩ := hcols b (qb b) hb
      refine ⟨?_, ?_⟩
      · simp only [L, List.mem_flatMap, List.mem_map]
        refine ⟨_, hs.mem, _, cols_mem _, _, ?_, _, ?_, rfl⟩
        · rw [e2]
          unfold tau2 ofl62
          rw [List.map_map]
          exact mem_pi_map _ (fun _ => Lt) _ fun p hp => (pcAt_mem (mem_opos (List.mem_filter.1 hp).1).2.2).2
        · have e : (mkL K (qb b)).map (·.1) = mkK K (qb b) := by unfold mkL mkK mkS; split <;> rfl
          rw [e]
          obtain ⟨kd, k1, k2⟩ := hs.x
          obtain ⟨kd', k3, k4⟩ := hs.y
          have px : (pcAt b (sfr (qb b).x)).kind = kd := by unfold pcAt; rw [qs_sfr, k2]; rfl
          have py : (pcAt b (sfr (qb b).y)).kind = kd' := by unfold pcAt; rw [qs_sfr, k4]; rfl
          unfold mkK kap mkS
          split
          · simp only [List.map_cons, List.map_nil, px]
            exact mem_pi_map [()] (fun _ => (qb b).kx) (fun _ => kd) fun _ _ => k1
          · simp only [List.map_cons, List.map_nil, px, py]
            exact mem_pi_map [true, false] (fun t => if t then (qb b).kx else (qb b).ky K) (fun t => if t then kd else kd')
              (by intro s _; cases s <;> simp [k1, k3])
      · simp only [Bool.and_eq_true, valid, ok, decide_eq_true_eq]
        refine ⟨⟨b, hb, hs, rfl⟩, ?_⟩
        rw [e1, e2]; exact okZ_board hDK hb.1 hb.2.1 hs
  refine h1.mono (fun _ h => h) ?_
  rw [Nat.le_div_iff_mul_le hD]
  have h2 : (S L fun x => if (valid x.1 x.2.1 && ok x.1 x.2.1 x.2.2.1 x.2.2.2) = true then 1 else 0) * D =
      S (pats DK K) fun q => S (pi (List.replicate 8 Cols)) fun l => if valid q l = true then
        NN2 (pst (ofCols l) 8).a (pst (ofCols l) 8).b (pst (ofCols l) 8).f (ol q l) (mkL K q) * D else 0 := by
    rw [← S_mul_right]
    simp only [L]
    rw [S_flatMap]
    apply S_congr; intro q _
    rw [S_flatMap]
    apply S_congr; intro l _
    rw [S_flatMap]
    by_cases hv : valid q l = true
    · simp only [S_map, hv, Bool.true_and, ite_true, S_mul_right]; rfl
    · have hv : valid q l = false := by simpa using hv
      simp [S_map, hv, S_zero]
  rw [h2]
  let gX : DC.Pat → List (List Sh) → Nat := fun q l =>
    if hl : ∃ b, PosP DK F R df dr b ∧ Shw DK b K q ∧ cols (ub b) = l then
      gA1 (ub hl.choose) F R (cellE2 df dr) (ofW2 df dr) (codeQ K q) * Hv h (pst (ub hl.choose) 8) (Bix (ub hl.choose) F R 8) else 0
  let gY : DC.Pat → List (List Sh) → Nat := fun q l =>
    if hl : ∃ b, PosP DK F R df dr b ∧ Shw DK b K q ∧ cols (ub b) = l then
      gA1 (ub hl.choose) F R (fun _ _ => e) (fun f r => Wb2 e z (dcls df dr f r)) (fun _ _ => 0) *
        Hv h (pst (ub hl.choose) 8) (Bix (ub hl.choose) F R 8) else 0
  have s1 := fun q => shapes1 F R df dr (cellE2 df dr) (ofW2 df dr) (codeQ K q) (fun f r => rfl) (Hv h) (valid q) (gX q) fun l _ hv => by
    have hl := of_decide_eq_true hv
    refine ⟨ub hl.choose, hl.choose_spec.2.2, shp_board hl.choose_spec.1.1 hl.choose_spec.1.2.1,
      fun f hf r hr => hl.choose_spec.2.1.fit f r hf hr, ?_⟩
    simp only [gX, hl, dite_true]; exact Nat.le_refl _
  have s2 := fun q => shapes1 F R df dr (fun _ _ => e) (fun f r => Wb2 e z (dcls df dr f r)) (fun _ _ => 0) (fun f r => Wb2_g _ _ _)
    (Hv h) (valid q) (gY q) fun l _ hv => by
      have hl := of_decide_eq_true hv
      refine ⟨ub hl.choose, hl.choose_spec.2.2, shp_board hl.choose_spec.1.1 hl.choose_spec.1.2.1, fun _ _ _ _ => trivial, ?_⟩
      simp only [gY, hl, dite_true]; exact Nat.le_refl _
  have h3 : ∀ q l, (if valid q l = true then NN2 (pst (ofCols l) 8).a (pst (ofCols l) 8).b (pst (ofCols l) 8).f (ol q l) (mkL K q) * D else 0) ≤
      16 * z * EwB F R df dr e * (rT q.ty * (if valid q l = true then gX q l else 0)) +
        6 * z ^ 2 * EwP F R df dr * (rT q.ty * (if valid q l = true then gY q l else 0)) := by
    intro q l
    by_cases hv : valid q l = true
    · rw [ite_eq_left hv, ite_eq_left hv, ite_eq_left hv]
      have hl := of_decide_eq_true hv
      have hb := hl.choose_spec
      obtain ⟨e1, e2⟩ := hcols _ q hb.1
      have e3 : cols (ub hl.choose) = l := hb.2.2
      simp only [gX, gY, hl, dite_true]
      rw [e3] at e1 e2
      rw [e1, e2]
      exact shapeP hT hE hz hb.1.1 hb.1.2.1 hb.2.1
    · rw [ite_eq_right hv]; exact Nat.zero_le _
  refine Nat.le_trans (S_mono fun q _ => S_mono fun l _ => h3 q l) ?_
  simp only [S_add, S_mul_left]
  refine Nat.add_le_add (Nat.mul_le_mul_left _ ?_) (Nat.mul_le_mul_left _ ?_)
  · refine Nat.le_trans (S_mono fun q _ => Nat.mul_le_mul_left _ (s1 q)) (Nat.le_trans ?_ hX)
    simp only [← S_mul_left]
    rw [S_comm]
    exact S_mono fun s _ => auto_ge hA (Hv h) s
  · refine Nat.le_trans (S_mono fun q _ => Nat.mul_le_mul_left _ (Nat.le_trans (s2 q) hY)) ?_
    rw [S_mul_right]
    exact Nat.mul_le_mul_right _ hρ

end Chess.R7
