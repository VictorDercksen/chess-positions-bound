import ChessBound.R7PatN
/-!
# Forced contents and the lines of `D`'s king on his file and his rank

The class of an officer at `D`'s king: on the file and the rank of the king the open line to distance `DK`, on the diagonals the neighbouring squares, knight
squares. State between two files: whether the rank of the king is open so far. Forced contents of a file as in `R7Pat` (`1` a marked officer, `4` a white pawn,
others empty).
-/

namespace Chess.R7.V
open Count R5 R6

/-! ## Classes and states -/

/-- Class of an officer at `D`'s king. -/
def dclV (DK : Nat) (u : Nat → Nat → Sh) (df dr f r : Nat) : Fl := if f = df ∨ r = dr then dcl6 DK u df dr f r else dcl6 1 u df dr f r

/-- Class on a square that is on no followed line. -/
def clV (df dr f r : Nat) : Fl := if absd f df = 1 ∧ absd r dr = 1 then .g else if absd f df * absd r dr = 2 then .h else .n

/-- Position of a square at `D`'s king, one state bit: the line on the file, or on the rank. -/
def kpV (DK df dr f r : Nat) : Kp :=
  if f = df then kdP DK df dr f r
  else if r = dr ∧ absd f df ≤ DK then
    (if df < f then .rt 1 (lnX DK df dr true 1 (absd f df + 1)) else .lt 1 (lnX DK df dr false 1 (absd f df + 1)))
  else .no

/-- The state before the cell `(f, r)`. -/
def kbV (u : Nat → Nat → Sh) (DK df dr f r : Nat) : Bool := if f = df then kb u DK df dr f r 0 else kb u DK df dr f r 1
/-- The state before file `f`. -/
def kFV (u : Nat → Nat → Sh) (DK df dr f : Nat) : Bool := kF u DK df dr f 1

section
variable {u : Nat → Nat → Sh} {DK df dr : Nat}

theorem bit_all : ∀ j < 8, ∀ t < 3, t ≠ 1 → (bitB j (2 ^ t) = true → bitB (j - 2 ^ t) 2 = bitB j 2) ∧ (bitB j (2 ^ t) = false → bitB (j + 2 ^ t) 2 = bitB j 2) := by
  decide

theorem kd_stepV (hdr : dr < 8) (hDK : 1 ≤ DK) {f r : Nat} (hf : f < 8) (hr : r < 8) (hne : ¬(f = df ∧ r = dr)) :
    let j := (kbV u DK df dr f r).toNat
    let j' := (kbV u DK df dr f (r + 1)).toNat
    let d := dclV DK u df dr f r
    (match kpV DK df dr f r with
      | .no => j' = j ∧ d = clV df dr f r
      | .rt b nx => ∃ o, bitB j b = o ∧ d = (if o then .o else .n) ∧ (o = true → b ≤ j) ∧
          j' = if u f r = .e ∧ (o && !nx) = false then j else if o then j - b else j
      | .lt b nx => ∃ o, bitB j b = (o && decide (u f r = .e) && nx) ∧ d = (if o then .o else .n) ∧
          j' = if (o && !(decide (u f r = .e) && nx)) then j + b else j
      | .kd => False) := by
  dsimp only
  have key := kd_step (u := u) (DK := DK) hdr hf hr hne
  dsimp only at key
  by_cases hF : f = df
  · subst hF
    have hd : dclV DK u f dr f r = dcl6 DK u f dr f r := by unfold dclV; exact ite_eq_left (.inl rfl)
    have hc : dcl6 DK u f dr f r = .o ∨ dcl6 DK u f dr f r = .n := by
      unfold dcl6 mcls; rw [ite_eq_left rfl]
      cases (if r < dr then vert u f (r + 1) dr else vert u f (dr + 1) r) <;> simp only [ite_true, Bool.false_eq_true, ite_false]
      · split <;> simp
      · split <;> simp
    have e : ∀ r, (kbV u DK f dr f r).toNat = enc (kb u DK f dr f r) := fun r => by rw [kb_king_enc]; unfold kbV; rw [ite_eq_left rfl]
    have hcl : ∀ o, lnC (dcl6 DK u f dr f r) = o → dcl6 DK u f dr f r = if o then .o else .n := by
      intro o ho; rcases hc with h | h <;> rw [h] at ho ⊢ <;> subst ho <;> rfl
    rw [e, e, hd]
    unfold kpV; rw [ite_eq_left rfl]
    cases hp : kdP DK f dr f r with
    | no =>
      rw [hp] at key
      refine ⟨key.1, key.2.trans ?_⟩
      have h0 : absd f f = 0 := by unfold absd; omega
      unfold clV
      rw [h0, ite_eq_right (by omega), ite_eq_right (by omega)]
    | rt b nx => rw [hp] at key; obtain ⟨o, k1, k2, _, k4, k5⟩ := key; exact ⟨o, k1, hcl o k2, k4, k5⟩
    | lt b nx => rw [hp] at key; obtain ⟨o, k1, k2, _, k5⟩ := key; exact ⟨o, k1, hcl o k2, k5⟩
    | kd => rw [hp] at key; exact key.elim
  · have e : ∀ r, kbV u DK df dr f r = bitB (enc (kb u DK df dr f r)) (2 ^ 1) := fun r => by
      rw [bitB_enc (by decide)]; unfold kbV; rw [ite_eq_right hF]
    have hd0 : dclV DK u df dr f r = if r = dr then dcl6 DK u df dr f r else dcl6 1 u df dr f r := by
      unfold dclV
      by_cases h : r = dr
      · rw [ite_eq_left (.inr h), ite_eq_left h]
      · rw [ite_eq_right (by simp [hF, h]), ite_eq_right h]
    rw [e, e]
    unfold kpV; rw [ite_eq_right hF]
    by_cases h1 : r = dr ∧ absd f df ≤ DK
    · -- on the rank of the king
      rw [ite_eq_left h1, hd0, ite_eq_left h1.1]
      obtain ⟨rfl, h2⟩ := h1
      have hl : lineOf df r f r = some 1 := by unfold lineOf; rw [ite_eq_right (by unfold absd; omega), ite_eq_left rfl]
      have hkp : kdP DK df r f r = if df < f then .rt (2 ^ 1) (lnX DK df r true 1 (absd f df + 1)) else .lt (2 ^ 1) (lnX DK df r false 1 (absd f df + 1)) := by
        unfold kdP; rw [ite_eq_right hF, ite_eq_right (by omega), hl]
      have hc : dcl6 DK u df r f r = .o ∨ dcl6 DK u df r f r = .n := by
        unfold dcl6 mcls; rw [ite_eq_right hF, hl]; dsimp only
        cases opn u df r (decide (df < f)) 1 (absd f df - 1) <;> simp only [ite_true, Bool.false_eq_true, ite_false]
        · split <;> simp
        · split <;> simp
      have hcl : ∀ o, lnC (dcl6 DK u df r f r) = o → dcl6 DK u df r f r = if o then .o else .n := by
        intro o ho; rcases hc with h | h <;> rw [h] at ho ⊢ <;> subst ho <;> rfl
      have q1 : ∀ j < 8, (bitB j 2 = true → bitB (j - 2) 2 = false) ∧ (bitB j 2 = false → bitB (j + 2) 2 = true) := by decide
      have q2 : ∀ b : Bool, bitB b.toNat 1 = b := by decide
      have hj := enc_lt (kb u DK df r f r)
      rw [hkp] at key
      by_cases h3 : df < f
      · rw [ite_eq_left h3] at key ⊢
        obtain ⟨o, k1, k2, _, _, k5⟩ := key
        refine ⟨o, by rw [q2]; exact k1, hcl o k2, ?_, ?_⟩
        · intro h; rw [k1, h]; decide
        · rw [k5]; clear k5
          generalize enc (kb u DK df r f r) = j at k1 hj ⊢
          generalize lnX DK df r true 1 (absd f df + 1) = nx
          have k1 : bitB j 2 = o := k1
          have := (q1 j hj).1
          have e2 : (2 : Nat) ^ 1 = 2 := rfl
          rw [e2]
          by_cases hu : u f r = .e <;> cases o <;> cases nx <;> simp [hu, k1] at this ⊢ <;> simp [this]
      · rw [ite_eq_right h3] at key ⊢
        obtain ⟨o, k1, k2, _, k5⟩ := key
        refine ⟨o, by rw [q2]; exact k1, hcl o k2, ?_⟩
        rw [k5]; clear k5
        generalize enc (kb u DK df r f r) = j at k1 hj ⊢
        generalize lnX DK df r false 1 (absd f df + 1) = nx at k1 ⊢
        have k1 : bitB j 2 = (o && decide (u f r = .e) && nx) := k1
        have := (q1 j hj).2
        have e2 : (2 : Nat) ^ 1 = 2 := rfl
        rw [e2]
        by_cases hu : u f r = .e <;> cases o <;> cases nx <;> simp [hu, k1] at this ⊢ <;> simp [this]
    · -- no followed line: the bit does not change
      rw [ite_eq_right h1, hd0]
      refine ⟨?_, ?_⟩
      · congr 1
        have hj := enc_lt (kb u DK df dr f r)
        unfold kdP at key; rw [ite_eq_right hF] at key
        by_cases h2 : DK < absd f df
        · rw [ite_eq_left h2] at key; rw [key.1]
        · rw [ite_eq_right h2] at key
          cases hl : lineOf df dr f r with
          | none => rw [hl] at key; rw [key.1]
          | some t =>
            rw [hl] at key; dsimp only at key
            have ht1 : t ≠ 1 := by
              rintro rfl
              have hrd : r = dr := by
                have := hl; unfold lineOf at this
                split at this
                · cases this
                · split at this
                  · assumption
                  · split at this <;> cases this
              exact h1 ⟨hrd, by omega⟩
            have ht : t < 3 := (lineOf_rk df dr hF hr hl).1
            have q := bit_all _ hj t ht ht1
            by_cases h3 : df < f
            · rw [ite_eq_left h3] at key
              obtain ⟨o, k1, _, _, _, k5⟩ := key
              rw [k5]
              split
              · rfl
              · split
                · rename_i ho; exact q.1 (k1.trans ho)
                · rfl
            · rw [ite_eq_right h3] at key
              obtain ⟨o, k1, _, _, k5⟩ := key
              rw [k5]
              split
              · rename_i ho
                refine q.2 (k1.trans ?_)
                generalize lnX DK df dr false t (absd f df + 1) = nx at ho ⊢
                cases o <;> cases nx <;> by_cases hu : u f r = .e <;> simp [hu] at ho ⊢
              · rfl
      · -- the class
        by_cases h2 : r = dr
        · rw [ite_eq_left h2]; subst h2
          have hl : lineOf df r f r = some 1 := by unfold lineOf; rw [ite_eq_right (by unfold absd at *; omega), ite_eq_left rfl]
          have h3 : DK < absd f df := by omega
          have hx := (mcls_line (u := u) hF hl).2
          have h4 : absd r r = 0 := by unfold absd; omega
          have : dcl6 DK u df r f r = .n := by
            unfold dcl6
            have hm : ¬ max (absd f df) (absd r r) ≤ DK := by omega
            cases hc : mcls u df r f r with
            | h => exact (hx hc).elim
            | n => dsimp only; rw [ite_eq_right hm]
            | o => dsimp only; rw [ite_eq_right hm]
            | g => dsimp only; rw [ite_eq_right hm]
          rw [this]; unfold clV; rw [h4, ite_eq_right (by omega), ite_eq_right (by omega)]
        · rw [ite_eq_right h2]
          have hne' : ¬(f = df ∧ r = dr) := hne
          unfold clV
          by_cases h3 : absd f df = 1 ∧ absd r dr = 1
          · rw [ite_eq_left h3]
            have hds : dcls df dr f r = .g := by
              unfold dcls; rw [ite_eq_left ⟨by omega, by omega⟩, ite_eq_right]
              rintro (h | h)
              · exact hF h
              · exact h2 h
            unfold dcl6; rw [dcls_mcls hne' (by decide) hds]; dsimp only; rw [ite_eq_left (by omega)]
          · rw [ite_eq_right h3]
            by_cases h4 : absd f df * absd r dr = 2
            · rw [ite_eq_left h4]
              have hds : dcls df dr f r = .h := by
                unfold dcls; rw [ite_eq_right, ite_eq_left h4]
                rintro ⟨a, b⟩
                have := Nat.mul_le_mul a b; omega
              unfold dcl6; rw [dcls_mcls hne' (by decide) hds]
            · rw [ite_eq_right h4]
              have h5 : ¬ max (absd f df) (absd r dr) ≤ 1 := by
                intro h
                have a : absd f df ≠ 0 := by unfold absd; omega
                have b : absd r dr ≠ 0 := by unfold absd; omega
                exact h3 ⟨by omega, by omega⟩
              unfold dcl6
              cases hc : mcls u df dr f r with
              | h => exact absurd (mcls_h hc) h4
              | n => dsimp only; rw [ite_eq_right h5]
              | o => dsimp only; rw [ite_eq_right h5]
              | g => dsimp only; rw [ite_eq_right h5]

/-! ## Cells -/

/-- Conditions on the weights: an officer on a line of `M`'s king has one weight. -/
def WOK (V : Nat → Nat → Fl → Fl → Nat) : Prop := ∀ f r d, V f r .g d = V f r .o d

/-- Terms for an empty square and for a man of class `d`, with the forced contents `c`. -/
def emC (c F R df dr e f r j : Nat) : List Tm := match c with | 1 => [] | 4 => [] | _ => empT F R df dr e f r j
def mnC (c : Nat) (V : Nat → Nat → Fl → Fl → Nat) (F R df dr e f r : Nat) (d : Fl) (j : Nat) : List Tm :=
  match c with
  | 0 => manV V F R df dr e f r d j
  | 1 => if (f = F ∧ r = R) ∨ (f = df ∧ r = dr) then [] else [.of (8 * e) (8 * e) j]
  | 4 => if (f = F ∧ r = R) ∨ (f = df ∧ r = dr) then [] else if pawnRk r then [if absd f F = 1 ∧ r = R + 1 then .wp e j else .pn e j] else []
  | _ => []

def cellC (E : Nat → Nat → Nat) (V : Nat → Nat → Fl → Fl → Nat) (DK F R df dr c f r j : Nat) : List Tm :=
  let em := emC c F R df dr (E f r) f r
  let mn := mnC c V F R df dr (E f r) f r
  match kpV DK df dr f r with
  | .no => em j ++ mn (clV df dr f r) j
  | .rt b nx => if bitB j b then em (if nx then j else j - b) ++ mn .o (j - b) else em j ++ mn .n j
  | .lt b nx => if bitB j b then (if nx then em j else [])
      else em j ++ (if nx then [] else em (j + b)) ++ mn .n j ++ mn .o (j + b)
  | .kd => if j = (if 1 ≤ dr then 1 else 0) then mn .n (if dr ≤ 6 then 1 else 0) else []

/-- Weight of a cell. -/
def gwC (E : Nat → Nat → Nat) (V : Nat → Nat → Fl → Fl → Nat) (C : Nat → Nat → Nat) (u : Nat → Nat → Sh) (DK F R df dr f r : Nat) : Nat :=
  if C f r = 1 then 8 * E f r else gwt u F R f r (E f r) fun m => V f r m (dclV DK u df dr f r)

theorem bitB01 (b : Bool) : bitB b.toNat 1 = b := by cases b <;> decide

section
variable {E : Nat → Nat → Nat} {V : Nat → Nat → Fl → Fl → Nat} {F R : Nat}

/-- A man that fits the forced contents. -/
theorem stepC_man (h : Shp u F R df dr) (hV : WOK V) (n : Nat) {c f r j j' e : Nat} (hf : f < 8) (hr : r < 8) (hc : fitC c (u f r)) (hu : u f r ≠ .e)
    {d : Fl} {t : List (List Tm)} (ht : ∀ tm ∈ mnC c V F R df dr e f r d j', tm ∈ (Cl.mk (kmP F R f r) t).tm j) :
    TStep ⟨kmP F R f r, t⟩ (u f r) j (8 * n + enc (bet u F R f r)) j' (8 * (n + R5.mm (u f r)) + enc (bet u F R f (r + 1)))
      (if c = 1 then 8 * e else gwt u F R f r e fun m => V f r m d) := by
  have hk := h.king f hf r hr
  have hx := h.other f hf r hr
  have nk : u f r = .m ∨ u f r = .w → ¬((f = F ∧ r = R) ∨ (f = df ∧ r = dr)) := by
    rintro hm (h1 | h1)
    · rw [hk.2 h1] at hm; rcases hm with h | h <;> cases h
    · rw [hx.2 h1] at hm; rcases hm with h | h <;> cases h
  unfold fitC at hc
  split at hc
  · rw [ite_eq_right (by decide)]
    exact step_man (df := df) (dr := dr) h n hf hr (hV f r d) hu ht
  · -- marked officer
    rw [ite_eq_left rfl]
    have hn := nk (.inl hc)
    have ho : u f r ≠ .o := by rw [hc]; decide
    have hx' : u f r ≠ .x := by rw [hc]; decide
    refine ⟨.of (8 * e) (8 * e) j', ht _ (by unfold mnC; rw [ite_eq_right hn]; exact List.mem_singleton.2 rfl), rfl, fun A P Q => ?_⟩
    have := km_trans h n hf hr e (8 * e) (8 * e) ho hx' A P Q
    rw [hc] at this ⊢
    rw [tp_of _ e _ _ _ (pawnRk r)]
    refine Nat.le_trans (Nat.le_of_eq ?_) this
    simp [gy]
  · -- marked pawn
    rw [ite_eq_right (by decide)]
    have hn := nk (.inr hc)
    have ho : u f r ≠ .o := by rw [hc]; decide
    have hx' : u f r ≠ .x := by rw [hc]; decide
    have hp := h.pawn f hf r hr (.inl hc)
    have key := km_trans h n hf hr e 0 0 ho hx'
    rw [hp] at key
    by_cases hs : absd f F = 1 ∧ r = R + 1
    · refine ⟨.wp e j', ht _ (by show _ ∈ (if _ then [] else if _ then _ else _ : List Tm); rw [ite_eq_right hn, ite_eq_left hp, ite_eq_left hs]; exact List.mem_singleton.2 rfl), rfl, fun A P Q => ?_⟩
      have := key A P Q
      rw [hc] at this ⊢
      rw [tp_wp _ e 0 0]
      simpa [gwt, hc, gy] using this
    · refine ⟨.pn e j', ht _ (by show _ ∈ (if _ then [] else if _ then _ else _ : List Tm); rw [ite_eq_right hn, ite_eq_left hp, ite_eq_right hs]; exact List.mem_singleton.2 rfl), rfl, fun A P Q => ?_⟩
      have := key A P Q
      rw [hc] at this ⊢
      rw [tp_pn _ e 0 0 _ _ (.inl rfl)]
      simpa [gwt, hc, gy] using this
  · exact (hu hc).elim

/-- An empty square that fits the forced contents. -/
theorem stepC_em (h : Shp u F R df dr) (n : Nat) {c f r j j' e : Nat} (hf : f < 8) (hr : r < 8) (hc : fitC c (u f r)) (hu : u f r = .e) (W : Fl → Nat)
    {t : List (List Tm)} (ht : ∀ tm ∈ emC c F R df dr e f r j', tm ∈ (Cl.mk (kmP F R f r) t).tm j) :
    TStep ⟨kmP F R f r, t⟩ (u f r) j (8 * n + enc (bet u F R f r)) j' (8 * (n + R5.mm (u f r)) + enc (bet u F R f (r + 1)))
      (if c = 1 then 8 * e else gwt u F R f r e W) := by
  have nk : ¬(f = F ∧ r = R ∨ f = df ∧ r = dr) := by
    rintro (h1 | h1)
    · rw [(h.king f hf r hr).2 h1] at hu; cases hu
    · rw [(h.other f hf r hr).2 h1] at hu; cases hu
  have h1 : c ≠ 1 := by rintro rfl; have hc : u f r = .m := hc; rw [hu] at hc; cases hc
  have h4 : c ≠ 4 := by rintro rfl; have hc : u f r = .w := hc; rw [hu] at hc; cases hc
  rw [ite_eq_right h1]
  refine step_em h n hf hr W hu (ht _ ?_)
  unfold emC
  split
  · exact (h1 rfl).elim
  · exact (h4 rfl).elim
  · unfold empT; rw [ite_eq_right nk]; exact List.mem_singleton.2 rfl

theorem cellC_step (h : Shp u F R df dr) (hV : WOK V) (hdr : dr < 8) (hDK : 1 ≤ DK) (C : Nat → Nat → Nat) (n : Nat) {f r : Nat} (hf : f < 8) (hr : r < 8)
    (hC : fitC (C f r) (u f r)) :
    TStep ⟨kmP F R f r, (List.range 2).map (cellC E V DK F R df dr (C f r) f r)⟩ (u f r) (kbV u DK df dr f r).toNat
      (8 * n + enc (bet u F R f r)) (kbV u DK df dr f (r + 1)).toNat (8 * (n + R5.mm (u f r)) + enc (bet u F R f (r + 1)))
      (gwC E V C u DK F R df dr f r) := by
  have htm : (Cl.mk (kmP F R f r) ((List.range 2).map (cellC E V DK F R df dr (C f r) f r))).tm (kbV u DK df dr f r).toNat =
      cellC E V DK F R df dr (C f r) f r (kbV u DK df dr f r).toNat := getD_range_map _ _ (by cases kbV u DK df dr f r <;> decide)
  have hx := h.other f hf r hr
  unfold gwC
  by_cases hD : f = df ∧ r = dr
  · have hu := hx.2 hD
    obtain ⟨rfl, rfl⟩ := hD
    have h0 : kpV DK f r f r = .kd := by unfold kpV kdP; rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl]
    have e : ∀ r', (kbV u DK f r f r').toNat = enc (kb u DK f r f r') := fun r' => by rw [kb_king_enc]; unfold kbV; rw [ite_eq_left rfl]
    have a : enc (kb u DK f r f r) = if 1 ≤ r then 1 else 0 := by
      rw [kb_king_enc]
      unfold kb lvC
      rw [ite_eq_left rfl, ite_eq_left (Nat.le_refl _), Nat.sub_self, show Nat.blt 0 DK = true from Nat.ble_eq_true_of_le hDK]
      simp only [bet, ite_true, Nat.le_refl, vert_nil]
      by_cases h1 : 1 ≤ r
      · rw [Nat.ble_eq_true_of_le h1, ite_eq_left h1]; rfl
      · rw [show Nat.ble 1 r = false from Bool.eq_false_iff.2 fun h => h1 (Nat.le_of_ble_eq_true h), ite_eq_right h1]; rfl
    have b : enc (kb u DK f r f (r + 1)) = if r ≤ 6 then 1 else 0 := by
      rw [kb_king_enc]
      unfold kb lvC
      rw [ite_eq_left rfl, ite_eq_right (by omega : ¬ r + 1 ≤ r), show Nat.ble (r + 1 - r) DK = true from Nat.ble_eq_true_of_le (by omega)]
      simp only [bet, ite_true]
      rw [ite_eq_right (by omega : ¬ r + 1 ≤ r), vert_nil]
      by_cases h1 : r ≤ 6
      · rw [show Nat.blt (r + 1) 8 = true from Nat.ble_eq_true_of_le (by omega), ite_eq_left h1]; rfl
      · rw [show Nat.blt (r + 1) 8 = false from Bool.eq_false_iff.2 fun h => by have := Nat.le_of_ble_eq_true h; omega, ite_eq_right h1]; rfl
    rw [show gwt u F R f r (E f r) (fun m => V f r m (dclV DK u f r f r)) = gwt u F R f r (E f r) fun m => V f r m .n from
      gwt_congr fun h1 => by rw [hu] at h1; cases h1]
    rw [e, e]
    refine stepC_man (df := f) (dr := r) h hV n hf hr hC (by rw [hu]; decide) fun tm ht => ?_
    rw [e] at htm
    rw [htm]
    unfold cellC
    rw [h0]
    dsimp only
    rw [ite_eq_left a, ← b]
    exact ht
  · have key := kd_stepV (u := u) (DK := DK) hdr hDK hf hr hD
    dsimp only at key
    cases hp : kpV DK df dr f r with
    | kd => rw [hp] at key; exact key.elim
    | no =>
      rw [hp] at key
      obtain ⟨k1, k2⟩ := key
      have hc : ∀ j, cellC E V DK F R df dr (C f r) f r j = emC (C f r) F R df dr (E f r) f r j ++
          mnC (C f r) V F R df dr (E f r) f r (dclV DK u df dr f r) j := by
        intro j; unfold cellC; rw [hp, k2]
      rw [k1]
      by_cases hu : u f r = .e
      · exact stepC_em h n hf hr hC hu _ fun tm ht => by rw [htm, hc]; exact List.mem_append_left _ ht
      · exact stepC_man h hV n hf hr hC hu fun tm ht => by rw [htm, hc]; exact List.mem_append_right _ ht
    | rt b nx =>
      rw [hp] at key
      obtain ⟨o, k1, k2, k4, k5⟩ := key
      have hc : cellC E V DK F R df dr (C f r) f r (kbV u DK df dr f r).toNat = if o then
          emC (C f r) F R df dr (E f r) f r (if nx then (kbV u DK df dr f r).toNat else (kbV u DK df dr f r).toNat - b) ++
            mnC (C f r) V F R df dr (E f r) f r .o ((kbV u DK df dr f r).toNat - b)
          else emC (C f r) F R df dr (E f r) f r (kbV u DK df dr f r).toNat ++
            mnC (C f r) V F R df dr (E f r) f r .n (kbV u DK df dr f r).toNat := by
        unfold cellC; rw [hp]; dsimp only; rw [k1]
      by_cases hu : u f r = .e
      · refine stepC_em h n hf hr hC hu _ fun tm ht => ?_
        rw [htm, hc]
        rw [k5] at ht
        cases o <;> cases nx <;> simp [hu] at ht ⊢ <;> exact .inl ht
      · refine stepC_man h hV n hf hr hC hu fun tm ht => ?_
        rw [htm, hc]
        rw [k5, ite_eq_right (by simp [hu]), k2] at ht
        cases o with
        | true => exact List.mem_append_right _ ht
        | false => exact List.mem_append_right _ ht
    | lt b nx =>
      rw [hp] at key
      obtain ⟨o, k1, k2, k5⟩ := key
      have hc : cellC E V DK F R df dr (C f r) f r (kbV u DK df dr f r).toNat = if (o && decide (u f r = .e) && nx) then
          (if nx then emC (C f r) F R df dr (E f r) f r (kbV u DK df dr f r).toNat else [])
          else emC (C f r) F R df dr (E f r) f r (kbV u DK df dr f r).toNat ++
            (if nx then [] else emC (C f r) F R df dr (E f r) f r ((kbV u DK df dr f r).toNat + b)) ++
            mnC (C f r) V F R df dr (E f r) f r .n (kbV u DK df dr f r).toNat ++
            mnC (C f r) V F R df dr (E f r) f r .o ((kbV u DK df dr f r).toNat + b) := by
        unfold cellC; rw [hp]; dsimp only; rw [k1]
      by_cases hu : u f r = .e
      · refine stepC_em h n hf hr hC hu _ fun tm ht => ?_
        rw [htm, hc]
        rw [k5] at ht
        cases o <;> cases nx <;> simp [hu] at ht ⊢ <;> simp [ht]
      · refine stepC_man h hV n hf hr hC hu fun tm ht => ?_
        rw [htm, hc]
        rw [k5, k2] at ht
        cases o <;> simp [hu] at ht ⊢ <;> simp [ht]
end

end

end Chess.R7.V
