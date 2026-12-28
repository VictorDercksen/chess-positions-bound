import ChessBound.R7Shp
/-!
# At most one checker: the states of the lines of `D`'s king along a shape
-/

namespace Chess.R7
open Count R5 R6

theorem bitB_enc {t : Nat} (ht : t < 3) (β : Nat → Bool) : bitB (enc β) (2 ^ t) = β t := by
  unfold enc
  match t, ht with
  | 0, _ => cases β 0 <;> cases β 1 <;> cases β 2 <;> rfl
  | 1, _ => cases β 0 <;> cases β 1 <;> cases β 2 <;> rfl
  | 2, _ => cases β 0 <;> cases β 1 <;> cases β 2 <;> rfl

section
variable (u : Nat → Nat → Sh) (DK df dr : Nat)

/-- The line `t` of `D`'s king is in the state before the cell `(f, r)`: it goes on within the distance, and it is open. -/
def lvC (f r t : Nat) : Bool :=
  if f = df then decide (t = 0) && (if r ≤ dr then Nat.ble 1 r && Nat.blt (dr - r) DK else Nat.blt r 8 && Nat.ble (r - dr) DK)
  else if df < f then (if passed dr t (f - df) r then lnX DK df dr true t (f - df + 1) else lnX DK df dr true t (f - df))
  else (if passed dr t (df - f) r then lnX DK df dr false t (df - f) else lnX DK df dr false t (df - f + 1))

/-- The state before the cell `(f, r)`. -/
def kb (f r t : Nat) : Bool := lvC DK df dr f r t && bet u df dr f r t

/-- The line `t` in the state before file `f`. -/
def lvF (f t : Nat) : Bool := if f ≤ df then lnX DK df dr false t (df + 1 - f) else lnX DK df dr true t (f - df)
def kF (f t : Nat) : Bool := lvF DK df dr f t && bord u df dr f t

variable {u DK df dr}

theorem liveL_eq (f : Nat) : liveL DK df dr f = enc (lvF DK df dr f) := by
  unfold liveL lvF
  have : ∀ g : Nat → Bool, ((List.range 3).filter fun t => g t).foldl (fun a t => a + 2 ^ t) 0 = enc g := by
    intro g
    unfold enc
    rw [show List.range 3 = [0, 1, 2] from rfl]
    simp only [List.filter_cons, List.filter_nil]
    cases g 0 <;> cases g 1 <;> cases g 2 <;> rfl
  have e := this fun t => if f ≤ df then lnX DK df dr false t (df + 1 - f) else lnX DK df dr true t (f - df)
  exact e

/-- States of a file. -/
theorem kF_mem (f : Nat) : enc (kF u DK df dr f) ∈ states DK df dr f := by
  unfold states
  dsimp only
  by_cases h : f = df
  · subst h
    rw [ite_eq_left rfl, liveL_eq, List.mem_singleton]
    apply enc_congr; intro t _
    unfold kF bord
    simp [R5.opn]
  · rw [ite_eq_right h, liveL_eq, List.mem_filter]
    refine ⟨List.mem_range.2 (enc_lt _), ?_⟩
    rw [List.all_eq_true]
    intro t ht
    have ht := List.mem_range.1 ht
    rw [bitB_enc ht, bitB_enc ht]
    unfold kF
    cases lvF DK df dr f t <;> simp

theorem kF_king : enc (kF u DK df dr df) = liveL DK df dr df := by
  rw [liveL_eq]; apply enc_congr; intro t _
  unfold kF bord; simp [R5.opn]

theorem kF_right : enc (kF u DK df dr (df + 1)) = liveL DK df dr (df + 1) := by
  rw [liveL_eq]; apply enc_congr; intro t _
  unfold kF bord
  rw [ite_eq_right (by omega : ¬ df + 1 ≤ df), show df + 1 - df - 1 = 0 by omega]; simp [R5.opn]

theorem kF_zero : enc (kF u DK df dr 0) = 0 := by
  have : ∀ t, kF u DK df dr 0 t = false := by
    intro t
    unfold kF lvF lnX
    rw [ite_eq_left (Nat.zero_le _)]
    have : Nat.ble (df + 1 - 0) df = false := Bool.eq_false_iff.2 fun h => by have := Nat.le_of_ble_eq_true h; omega
    simp only [Bool.false_eq_true, ite_false, this, Bool.and_false, Bool.false_and]
  unfold enc; rw [this, this, this]; rfl

theorem rk_none_lnX {δ : Bool} {t i : Nat} (h : rk dr t i = none) : lnX DK df dr δ t i = false := by
  unfold lnX
  match t with
  | 0 =>
    simp only [rk] at h; split at h
    · cases h
    · rename_i h1
      have : Nat.ble i dr = false := Bool.eq_false_iff.2 fun h => h1 (Nat.le_of_ble_eq_true h)
      simp [this]
  | 1 => cases h
  | t + 2 =>
    simp only [rk] at h; split at h
    · cases h
    · rename_i h1
      have : Nat.blt (dr + i) 8 = false := Bool.eq_false_iff.2 fun h => h1 (Nat.le_of_ble_eq_true h)
      simp [this]

theorem lnX_succ {δ : Bool} {t i : Nat} (h : lnX DK df dr δ t i = false) : lnX DK df dr δ t (i + 1) = false := by
  apply Bool.eq_false_iff.2
  intro h1
  apply Bool.eq_false_iff.1 h
  unfold lnX at h1 ⊢
  simp only [Bool.and_eq_true] at h1 ⊢
  obtain ⟨⟨h2, h3⟩, h4⟩ := h1
  have h2 := Nat.le_of_ble_eq_true h2
  refine ⟨⟨Nat.ble_eq_true_of_le (by omega), ?_⟩, ?_⟩
  · cases δ with
    | true => simp only [ite_true] at h3 ⊢; have := Nat.le_of_ble_eq_true h3; exact Nat.ble_eq_true_of_le (by omega)
    | false => simp only [Bool.false_eq_true, ite_false] at h3 ⊢; have := Nat.le_of_ble_eq_true h3; exact Nat.ble_eq_true_of_le (by omega)
  · match t with
    | 0 => have := Nat.le_of_ble_eq_true h4; exact Nat.ble_eq_true_of_le (by omega)
    | 1 => rfl
    | t + 2 => have := Nat.le_of_ble_eq_true h4; exact Nat.ble_eq_true_of_le (by omega)

/-- Before the first cell of another file. -/
theorem kb_zero {f : Nat} (hf : f ≠ df) (t : Nat) : kb u DK df dr f 0 t = kF u DK df dr f t := by
  unfold kb kF
  rw [bet_zero (u := u) hf]
  congr 1
  unfold lvC lvF
  rw [ite_eq_right hf]
  by_cases h1 : df < f
  · rw [ite_eq_left h1, ite_eq_right (by omega : ¬ f ≤ df)]
    unfold passed
    cases hk : rk dr t (f - df) with
    | none => simp only [ite_true]; rw [rk_none_lnX hk, lnX_succ (rk_none_lnX hk)]
    | some y => simp
  · rw [ite_eq_right h1, ite_eq_left (by omega : f ≤ df)]
    unfold passed
    cases hk : rk dr t (df - f) with
    | none =>
      simp only [ite_true]; rw [rk_none_lnX hk, show df + 1 - f = df - f + 1 by omega, lnX_succ (rk_none_lnX hk)]
    | some y => simp [show df + 1 - f = df - f + 1 by omega]

theorem kb_eight (hdr : dr < 8) {f : Nat} (hf : f ≠ df) {t : Nat} (ht : t < 3) : kb u DK df dr f 8 t = kF u DK df dr (f + 1) t := by
  unfold kb kF
  rw [bet_eight (u := u) hdr hf ht]
  congr 1
  unfold lvC lvF
  rw [ite_eq_right hf]
  have hp : ∀ i, passed dr t i 8 = true := by
    intro i; unfold passed
    cases hk : rk dr t i with
    | none => rfl
    | some y => simp [rk_lt hdr ht hk]
  rw [hp, hp]
  by_cases h1 : df < f
  · rw [ite_eq_left h1, ite_eq_right (by omega : ¬ f + 1 ≤ df), ite_eq_left rfl, show f + 1 - df = f - df + 1 by omega]
  · rw [ite_eq_right h1, ite_eq_left (by omega : f + 1 ≤ df), ite_eq_left rfl, show df + 1 - (f + 1) = df - f by omega]

/-- In the file of the king only the line upwards or downwards counts, and it is not in the state at the ends. -/
theorem kb_king_enc (r : Nat) : enc (kb u DK df dr df r) = (kb u DK df dr df r 0).toNat := by
  have : ∀ t, t ≠ 0 → kb u DK df dr df r t = false := by
    intro t ht; unfold kb lvC; simp [ht]
  unfold enc; rw [this 1 (by decide), this 2 (by decide)]; simp

theorem kb_king_zero : enc (kb u DK df dr df 0) = 0 := by
  rw [kb_king_enc]
  have : kb u DK df dr df 0 0 = false := by unfold kb lvC; simp
  rw [this]; rfl

theorem kb_king_eight (hdr : dr < 8) : enc (kb u DK df dr df 8) = 0 := by
  rw [kb_king_enc]
  have : kb u DK df dr df 8 0 = false := by
    unfold kb lvC; rw [ite_eq_left rfl, ite_eq_right (by omega : ¬ 8 ≤ dr)]
    simp
  rw [this]; rfl

/-! ## One cell -/

/-- Class of an officer at `D`'s king, as `dcl6`. -/
theorem dcl_line {f r : Nat} (h : lnC (dcl6 DK u df dr f r) = true) (td : Nat) :
    wD td (dcl6 DK u df dr f r) = wD td .o := by
  cases hd : dcl6 DK u df dr f r with
  | o => rfl
  | g => rfl
  | n => rw [hd] at h; cases h
  | h => rw [hd] at h; cases h

/-- What the position at `D`'s king says about the states before and behind the cell and about the class. `o`: the line of the cell is open up
to the cell. -/
theorem kd_step (hdr : dr < 8) {f r : Nat} (hf : f < 8) (hr : r < 8) (hne : ¬(f = df ∧ r = dr)) :
    let j := enc (kb u DK df dr f r)
    let j' := enc (kb u DK df dr f (r + 1))
    let d := dcl6 DK u df dr f r
    (match kdP DK df dr f r with
      | .no => j' = j ∧ d = (if absd f df * absd r dr = 2 then .h else .n)
      | .rt b nx => ∃ o, bitB j b = o ∧ lnC d = o ∧ (o = false → d = .n) ∧ (o = true → b ≤ j) ∧
          j' = if u f r = .e ∧ (o && !nx) = false then j else if o then j - b else j
      | .lt b nx => ∃ o, bitB j b = (o && decide (u f r = .e) && nx) ∧ lnC d = o ∧ (o = false → d = .n) ∧
          j' = if (o && !(decide (u f r = .e) && nx)) then j + b else j
      | .kd => False) := by
  dsimp only
  by_cases hF : f = df
  · subst hF
    have hrd : r ≠ dr := fun e => hne ⟨rfl, e⟩
    unfold kdP
    rw [ite_eq_left rfl, ite_eq_right hrd]
    have hd : dcl6 DK u f dr f r = if absd r dr ≤ DK then
        (if (if r < dr then vert u f (r + 1) dr else vert u f (dr + 1) r) then .o else .n) else .n := by
      unfold dcl6 mcls
      rw [ite_eq_left rfl]
      have : max (absd f f) (absd r dr) = absd r dr := by unfold absd; omega
      cases (if r < dr then vert u f (r + 1) dr else vert u f (dr + 1) r) <;> simp only [ite_true, Bool.false_eq_true, ite_false, this]
    have h2 : ¬ absd f f * absd r dr = 2 := by unfold absd; simp
    by_cases h1 : DK < absd r dr
    · rw [ite_eq_left h1]
      dsimp only
      rw [hd, ite_eq_right (by omega), ite_eq_right h2]
      refine ⟨?_, rfl⟩
      rw [kb_king_enc, kb_king_enc]
      have a : kb u DK f dr f r 0 = false := by
        unfold kb lvC absd at *
        rw [ite_eq_left rfl]
        by_cases h3 : r ≤ dr
        · rw [ite_eq_left h3, show Nat.blt (dr - r) DK = false from Bool.eq_false_iff.2 fun h => by have := Nat.le_of_ble_eq_true h; omega]; simp
        · rw [ite_eq_right h3, show Nat.ble (r - dr) DK = false from Bool.eq_false_iff.2 fun h => by have := Nat.le_of_ble_eq_true h; omega]; simp
      have b : kb u DK f dr f (r + 1) 0 = false := by
        unfold kb lvC absd at *
        rw [ite_eq_left rfl]
        by_cases h3 : r + 1 ≤ dr
        · rw [ite_eq_left h3, show Nat.blt (dr - (r + 1)) DK = false from Bool.eq_false_iff.2 fun h => by have := Nat.le_of_ble_eq_true h; omega]; simp
        · rw [ite_eq_right h3, show Nat.ble (r + 1 - dr) DK = false from Bool.eq_false_iff.2 fun h => by have := Nat.le_of_ble_eq_true h; omega]; simp
      rw [a, b]
    · rw [ite_eq_right h1]
      rw [ite_eq_left (by omega : absd r dr ≤ DK)] at hd
      have hbit : ∀ r, bitB (enc (kb u DK f dr f r)) 1 = kb u DK f dr f r 0 := fun r => bitB_enc (by decide : 0 < 3) _
      by_cases h3 : dr < r
      · rw [ite_eq_left h3]
        dsimp only
        rw [ite_eq_right (by omega : ¬ r < dr)] at hd
        have a : kb u DK f dr f r 0 = vert u f (dr + 1) r := by
          unfold kb lvC absd at *
          rw [ite_eq_left rfl, ite_eq_right (by omega : ¬ r ≤ dr), Nat.ble_eq_true_of_le (by omega : r - dr ≤ DK),
            show Nat.blt r 8 = true from Nat.ble_eq_true_of_le hr]
          simp only [bet, ite_true]; rw [ite_eq_right (by omega : ¬ r ≤ dr)]; simp
        have b : kb u DK f dr f (r + 1) 0 = ((Nat.blt (r - dr) DK && Nat.blt r 7) && (vert u f (dr + 1) r && decide (u f r = .e))) := by
          unfold kb lvC
          rw [ite_eq_left rfl, ite_eq_right (by omega : ¬ r + 1 ≤ dr)]
          simp only [bet, ite_true]; rw [ite_eq_right (by omega : ¬ r + 1 ≤ dr), vert_up u f dr hr h3]
          have : Nat.ble (r + 1 - dr) DK = Nat.blt (r - dr) DK := by
            show _ = Nat.ble (r - dr + 1) DK
            rw [show r + 1 - dr = r - dr + 1 by omega]
          rw [this]
          have : Nat.blt (r + 1) 8 = Nat.blt r 7 := rfl
          rw [this]
          cases Nat.blt (r - dr) DK <;> cases Nat.blt r 7 <;> simp
        refine ⟨vert u f (dr + 1) r, by rw [hbit, a], ?_, ?_, ?_, ?_⟩
        · rw [hd]; cases vert u f (dr + 1) r <;> rfl
        · intro h; rw [hd, h]; rfl
        · intro h; rw [kb_king_enc, a, h]; decide
        · rw [kb_king_enc, kb_king_enc, a, b]
          generalize vert u f (dr + 1) r = o
          generalize (Nat.blt (r - dr) DK && Nat.blt r 7) = nx
          by_cases hu : u f r = .e <;> cases o <;> cases nx <;> simp [hu]
      · rw [ite_eq_right h3]
        have h3 : r < dr := by omega
        dsimp only
        rw [ite_eq_left h3] at hd
        have a : kb u DK f dr f (r + 1) 0 = vert u f (r + 1) dr := by
          unfold kb lvC absd at *
          rw [ite_eq_left rfl, ite_eq_left (by omega : r + 1 ≤ dr), show Nat.blt (dr - (r + 1)) DK = true from Nat.ble_eq_true_of_le (by omega),
            show Nat.ble 1 (r + 1) = true from Nat.ble_eq_true_of_le (by omega)]
          simp only [bet, ite_true]; rw [ite_eq_left (by omega : r + 1 ≤ dr)]; simp
        have b : kb u DK f dr f r 0 = ((Nat.blt (dr - r) DK && Nat.ble 1 r) && (vert u f (r + 1) dr && decide (u f r = .e))) := by
          unfold kb lvC
          rw [ite_eq_left rfl, ite_eq_left (by omega : r ≤ dr)]
          simp only [bet, ite_true]; rw [ite_eq_left (by omega : r ≤ dr), vert_down u f dr hdr h3]
          cases Nat.blt (dr - r) DK <;> cases Nat.ble 1 r <;> simp
        refine ⟨vert u f (r + 1) dr, ?_, ?_, ?_, ?_⟩
        · rw [hbit, b]
          cases vert u f (r + 1) dr <;> cases (Nat.blt (dr - r) DK && Nat.ble 1 r) <;> simp
        · rw [hd]; cases vert u f (r + 1) dr <;> rfl
        · intro h; rw [hd, h]; rfl
        · rw [kb_king_enc, kb_king_enc, a, b]
          generalize vert u f (r + 1) dr = o
          generalize (Nat.blt (dr - r) DK && Nat.ble 1 r) = nx
          by_cases hu : u f r = .e <;> cases o <;> cases nx <;> simp [hu]
  · unfold kdP
    rw [ite_eq_right hF]
    -- a line that does not cross here keeps its state
    have same : ∀ t, rk dr t (absd f df) ≠ some r → kb u DK df dr f r t = kb u DK df dr f (r + 1) t := by
      intro t ht
      unfold kb
      rw [bet_same u df dr hF ht]
      congr 1
      unfold lvC
      rw [ite_eq_right hF, ite_eq_right hF]
      by_cases h1 : df < f
      · rw [ite_eq_left h1, ite_eq_left h1, passed_same (R := dr) (by rwa [show absd f df = f - df by unfold absd; omega] at ht)]
      · rw [ite_eq_right h1, ite_eq_right h1, passed_same (R := dr) (by rwa [show absd f df = df - f by unfold absd; omega] at ht)]
    have hd0 : ∀ x : Fl, x ≠ .h → mcls u df dr f r = x → dcl6 DK u df dr f r = if max (absd f df) (absd r dr) ≤ DK then x else .n := by
      intro x hx hm
      unfold dcl6; rw [hm]
      cases x <;> first | rfl | exact (hx rfl).elim
    by_cases h0 : DK < absd f df
    · rw [ite_eq_left h0]
      dsimp only
      have dead : ∀ r t, kb u DK df dr f r t = false := by
        intro r t
        unfold kb lvC
        rw [ite_eq_right hF]
        have e : ∀ δ i, DK < i → lnX DK df dr δ t i = false := by
          intro δ i hi; unfold lnX
          rw [show Nat.ble i DK = false from Bool.eq_false_iff.2 fun h => by have := Nat.le_of_ble_eq_true h; omega]; simp
        unfold absd at h0
        by_cases h1 : df < f
        · rw [ite_eq_left h1, e _ _ (by omega), e _ _ (by omega)]; simp
        · rw [ite_eq_right h1, e _ _ (by omega), e _ _ (by omega)]; simp
      refine ⟨enc_congr fun t _ => by rw [dead, dead], ?_⟩
      cases hl : lineOf df dr f r with
      | none =>
        have hm := mcls_off (u := u) hF hl
        by_cases h2 : absd f df * absd r dr = 2
        · rw [ite_eq_left h2] at hm ⊢; unfold dcl6; rw [hm]
        · rw [ite_eq_right h2] at hm ⊢; rw [hd0 _ (by decide) hm]; split <;> rfl
      | some t =>
        have hm := mcls_line (u := u) hF hl
        rw [hd0 _ hm.2 rfl, ite_eq_right (by omega)]
        rw [ite_eq_right]
        intro h2
        have := mul_two h2
        unfold lineOf at hl
        unfold absd at *
        split at hl
        · omega
        · split at hl
          · omega
          · split at hl
            · omega
            · cases hl
    · rw [ite_eq_right h0]
      cases hl : lineOf df dr f r with
      | none =>
        dsimp only
        refine ⟨enc_congr fun t ht => (same t (lineOf_none df dr ht hl)).symm, ?_⟩
        have hm := mcls_off (u := u) hF hl
        by_cases h2 : absd f df * absd r dr = 2
        · rw [ite_eq_left h2] at hm ⊢; unfold dcl6; rw [hm]
        · rw [ite_eq_right h2] at hm ⊢; rw [hd0 _ (by decide) hm]; split <;> rfl
      | some t =>
        dsimp only
        obtain ⟨ht, h1, h2⟩ := lineOf_rk df dr hF hr hl
        have hm := mcls_line (u := u) hF hl
        have hmax : max (absd f df) (absd r dr) = absd f df := by
          unfold lineOf at hl; unfold absd at *
          split at hl
          · omega
          · split at hl
            · omega
            · split at hl
              · omega
              · cases hl
        have hd := hd0 _ hm.2 rfl
        rw [hmax, ite_eq_left (by omega)] at hd
        have off : R5.Off t (kb u DK df dr f r) (kb u DK df dr f (r + 1)) := fun s hs hst => same s (h2 s hs hst)
        have ho := enc_off ht off
        have hdn : ∀ o, lnC (mcls u df dr f r) = o → (o = false → dcl6 DK u df dr f r = .n) := by
          intro o ho h3
          rw [hd]; rw [h3] at ho
          cases hc : mcls u df dr f r with
          | n => rfl
          | h => exact (hm.2 hc).elim
          | o => rw [hc] at ho; cases ho
          | g => rw [hc] at ho; cases ho
        have hex : ∀ δ, (if δ then df < f else f < df) → lnX DK df dr δ t (absd f df) = true := by
          intro δ hδ
          unfold lnX
          simp only [Bool.and_eq_true]
          refine ⟨⟨Nat.ble_eq_true_of_le (by omega), ?_⟩, ?_⟩
          · cases δ with
            | true => simp only [ite_true] at hδ ⊢; exact Nat.ble_eq_true_of_le (by unfold absd; omega)
            | false => simp only [Bool.false_eq_true, ite_false] at hδ ⊢; exact Nat.ble_eq_true_of_le (by unfold absd; omega)
          · match t, ht with
            | 0, _ => simp only [rk] at h1; split at h1
                      · exact Nat.ble_eq_true_of_le (by assumption)
                      · cases h1
            | 1, _ => rfl
            | 2, _ => simp only [rk] at h1; split at h1
                      · exact Nat.ble_eq_true_of_le (by omega)
                      · cases h1
        have p0 : passed dr t (absd f df) r = false := by unfold passed; rw [h1]; simp
        have p1 : passed dr t (absd f df) (r + 1) = true := by unfold passed; rw [h1]; simp
        by_cases h3 : df < f
        · rw [ite_eq_left h3]
          dsimp only
          have ea : f - df = absd f df := by unfold absd; omega
          have hb := bet_right u df dr h3 h1
          rw [decide_eq_true h3] at hm
          have a : kb u DK df dr f r t = opn u df dr true t (absd f df - 1) := by
            unfold kb lvC; rw [ite_eq_right hF, ite_eq_left h3, ea, p0, hb.1]
            simp only [Bool.false_eq_true, ite_false]
            rw [hex true (by simpa using h3)]; simp
          have b : kb u DK df dr f (r + 1) t = (lnX DK df dr true t (absd f df + 1) && (opn u df dr true t (absd f df - 1) && decide (u f r = .e))) := by
            unfold kb lvC; rw [ite_eq_right hF, ite_eq_left h3, ea, p1, hb.2, ite_eq_left rfl]
          refine ⟨opn u df dr true t (absd f df - 1), by rw [bitB_enc ht, a], by rw [hd]; exact hm.1, hdn _ hm.1, ?_, ?_⟩
          · intro h4; rw [b, a, h4] at ho; simp only [Bool.toNat_true, Nat.one_mul] at ho
            cases hx : (lnX DK df dr true t (absd f df + 1) && (true && decide (u f r = .e))) with
            | false => rw [hx] at ho; simp only [Bool.toNat_false, Nat.zero_mul, Nat.add_zero] at ho; omega
            | true =>
              have hq := bitB_enc ht (kb u DK df dr f r)
              rw [a, h4] at hq
              unfold bitB at hq
              have hq := Nat.eq_of_beq_eq_true hq
              have hp := Nat.two_pow_pos t
              rcases Nat.lt_or_ge (enc (kb u DK df dr f r)) (2 ^ t) with h5 | h5
              · rw [Nat.div_eq_of_lt h5] at hq; simp at hq
              · exact h5
          · rw [b, a] at ho
            generalize opn u df dr true t (absd f df - 1) = o at ho ⊢
            generalize lnX DK df dr true t (absd f df + 1) = nx at ho ⊢
            by_cases hu : u f r = .e <;> cases o <;> cases nx <;> simp [hu] at ho ⊢ <;> omega
        · rw [ite_eq_right h3]
          dsimp only
          have h3 : f < df := by omega
          have ea : df - f = absd f df := by unfold absd; omega
          have hb := bet_left u df dr h3 h1
          rw [decide_eq_false (by omega : ¬ df < f)] at hm
          have a : kb u DK df dr f (r + 1) t = opn u df dr false t (absd f df - 1) := by
            unfold kb lvC; rw [ite_eq_right hF, ite_eq_right (by omega : ¬ df < f), ea, p1, hb.1, ite_eq_left rfl,
              hex false (by simpa using h3)]; simp
          have b : kb u DK df dr f r t = (lnX DK df dr false t (absd f df + 1) && (opn u df dr false t (absd f df - 1) && decide (u f r = .e))) := by
            unfold kb lvC; rw [ite_eq_right hF, ite_eq_right (by omega : ¬ df < f), ea, p0, hb.2]
            simp only [Bool.false_eq_true, ite_false]
          refine ⟨opn u df dr false t (absd f df - 1), ?_, by rw [hd]; exact hm.1, hdn _ hm.1, ?_⟩
          · rw [bitB_enc ht, b]
            cases opn u df dr false t (absd f df - 1) <;> cases lnX DK df dr false t (absd f df + 1) <;> simp
          · rw [b, a] at ho
            generalize opn u df dr false t (absd f df - 1) = o at ho ⊢
            generalize lnX DK df dr false t (absd f df + 1) = nx at ho ⊢
            by_cases hu : u f r = .e <;> cases o <;> cases nx <;> simp [hu] at ho ⊢ <;> omega

theorem ofW_line {e td : Nat} {d : Fl} (h : lnC d = true) (m : Fl) : ofW e td m d = ofW e td m .o := by
  cases d <;> first | rfl | cases h

theorem getD_range_map {α : Type} (n : Nat) (g : Nat → List α) {j : Nat} (hj : j < n) : ((List.range n).map g).getD j [] = g j := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]; rfl

/-- Weight of the contents of a cell. -/
def gw7 (u : Nat → Nat → Sh) (DK F R df dr td f r : Nat) : Nat :=
  gwt u F R f r (cellE DK df dr td f r) fun m => ofW (cellE DK df dr td f r) td m (dcl6 DK u df dr f r)

theorem gwt_congr {F R f r e : Nat} {W W' : Fl → Nat} (h : u f r = .m → ∀ m, W m = W' m) : gwt u F R f r e W = gwt u F R f r e W' := by
  unfold gwt
  cases hu : u f r with
  | m => exact h hu _
  | _ => rfl

theorem cell7 {F R : Nat} (h : Shp u F R df dr) (hdf : df < 8) (hdr : dr < 8) (hDK : 1 ≤ DK) (td n : Nat) {f r : Nat} (hf : f < 8) (hr : r < 8) :
    TStep ⟨kmP F R f r, (List.range (if f = df then 2 else 8)).map (cellT DK F R df dr td f r)⟩ (u f r) (enc (kb u DK df dr f r))
      (8 * n + enc (bet u F R f r)) (enc (kb u DK df dr f (r + 1))) (8 * (n + R5.mm (u f r)) + enc (bet u F R f (r + 1)))
      (gw7 u DK F R df dr td f r) := by
  have hlt : enc (kb u DK df dr f r) < if f = df then 2 else 8 := by
    split
    · rename_i h1; subst h1; rw [kb_king_enc]; cases kb u DK f dr f r 0 <;> decide
    · exact enc_lt _
  have htm : (Cl.mk (kmP F R f r) ((List.range (if f = df then 2 else 8)).map (cellT DK F R df dr td f r))).tm (enc (kb u DK df dr f r)) =
      cellT DK F R df dr td f r (enc (kb u DK df dr f r)) := getD_range_map _ _ hlt
  have hk := h.king f hf r hr
  have hx := h.other f hf r hr
  have hW : ∀ e d, (fun m => ofW e td m d) .g = (fun m => ofW e td m d) .o := fun e d => rfl
  unfold gw7
  by_cases hD : f = df ∧ r = dr
  · -- the king of `D`
    have hu := hx.2 hD
    obtain ⟨rfl, rfl⟩ := hD
    have h0 : kdP DK f r f r = .kd := by unfold kdP; rw [ite_eq_left rfl, ite_eq_left rfl]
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
    rw [gwt_congr (W' := fun m => ofW (cellE DK f r td f r) td m .n) fun h1 => by rw [hu] at h1; cases h1]
    refine step_man (df := f) (dr := r) h n hf hr (hW _ _) (by rw [hu]; decide) fun tm ht => ?_
    rw [htm]
    unfold cellT
    rw [h0]
    dsimp only
    rw [ite_eq_left a, ← b]
    exact ht
  · have key := kd_step (u := u) (DK := DK) hdr hf hr hD
    dsimp only at key
    have em : ∀ j e, u f r = .e → empT F R df dr e f r j = [.em e j] := by
      intro j e hu
      unfold empT
      apply ite_eq_right
      rintro (h1 | h1)
      · rw [hk.2 h1] at hu; cases hu
      · exact hD h1
    cases hp : kdP DK df dr f r with
    | kd => rw [hp] at key; exact key.elim
    | no =>
      rw [hp] at key
      obtain ⟨k1, k2⟩ := key
      have hc : ∀ j, cellT DK F R df dr td f r j = empT F R df dr (cellE DK df dr td f r) f r j ++
          manT F R df dr td (cellE DK df dr td f r) f r (dcl6 DK u df dr f r) j := by
        intro j; unfold cellT; rw [hp, k2]
      rw [k1]
      by_cases hu : u f r = .e
      · refine step_em h n hf hr _ hu ?_
        rw [htm, hc, em _ _ hu]; exact List.mem_cons_self
      · refine step_man (df := df) (dr := dr) h n hf hr (hW _ _) hu fun tm ht => ?_
        rw [htm, hc]; exact List.mem_append_right _ ht
    | rt b nx =>
      rw [hp] at key
      obtain ⟨o, k1, k2, k3, k4, k5⟩ := key
      have hc : cellT DK F R df dr td f r (enc (kb u DK df dr f r)) = if o then
          empT F R df dr (cellE DK df dr td f r) f r (if nx then enc (kb u DK df dr f r) else enc (kb u DK df dr f r) - b) ++
            manT F R df dr td (cellE DK df dr td f r) f r .o (enc (kb u DK df dr f r) - b)
          else empT F R df dr (cellE DK df dr td f r) f r (enc (kb u DK df dr f r)) ++
            manT F R df dr td (cellE DK df dr td f r) f r .n (enc (kb u DK df dr f r)) := by
        unfold cellT; rw [hp]; dsimp only; rw [k1]
      by_cases hu : u f r = .e
      · refine step_em h n hf hr _ hu ?_
        rw [htm, hc, k5]
        cases o <;> cases nx <;> simp [hu, em _ _ hu]
      · cases o with
        | true =>
          rw [gwt_congr (W' := fun m => ofW (cellE DK df dr td f r) td m .o) fun _ m => ofW_line k2 m]
          refine step_man (df := df) (dr := dr) h n hf hr (hW _ _) hu fun tm ht => ?_
          rw [htm, hc, ite_eq_left rfl]
          rw [k5, ite_eq_right (by simp [hu]), ite_eq_left rfl] at ht
          exact List.mem_append_right _ ht
        | false =>
          rw [k3 rfl]
          refine step_man (df := df) (dr := dr) h n hf hr (hW _ _) hu fun tm ht => ?_
          rw [htm, hc]
          rw [k5, ite_eq_right (by simp [hu])] at ht
          exact List.mem_append_right _ ht
    | lt b nx =>
      rw [hp] at key
      obtain ⟨o, k1, k2, k3, k5⟩ := key
      have hc : cellT DK F R df dr td f r (enc (kb u DK df dr f r)) = if (o && decide (u f r = .e) && nx) then
          (if nx then empT F R df dr (cellE DK df dr td f r) f r (enc (kb u DK df dr f r)) else [])
          else empT F R df dr (cellE DK df dr td f r) f r (enc (kb u DK df dr f r)) ++
            (if nx then [] else empT F R df dr (cellE DK df dr td f r) f r (enc (kb u DK df dr f r) + b)) ++
            manT F R df dr td (cellE DK df dr td f r) f r .n (enc (kb u DK df dr f r)) ++
            manT F R df dr td (cellE DK df dr td f r) f r .o (enc (kb u DK df dr f r) + b) := by
        unfold cellT; rw [hp]; dsimp only; rw [k1]
      by_cases hu : u f r = .e
      · refine step_em h n hf hr _ hu ?_
        rw [htm, hc, k5]
        cases o <;> cases nx <;> simp [hu, em _ _ hu]
      · rw [show (o && decide (u f r = .e) && nx) = false by simp [hu]] at hc
        cases o with
        | true =>
          rw [gwt_congr (W' := fun m => ofW (cellE DK df dr td f r) td m .o) fun _ m => ofW_line k2 m]
          refine step_man (df := df) (dr := dr) h n hf hr (hW _ _) hu fun tm ht => ?_
          rw [htm, hc]
          rw [k5, ite_eq_left (by simp [hu])] at ht
          exact List.mem_append_right _ ht
        | false =>
          rw [k3 rfl]
          refine step_man (df := df) (dr := dr) h n hf hr (hW _ _) hu fun tm ht => ?_
          rw [htm, hc]
          rw [k5, ite_eq_right (by simp)] at ht
          exact List.mem_append_left _ (List.mem_append_right _ ht)

/-- A file of a shape. -/
theorem file7 {F R : Nat} (h : Shp u F R df dr) (hdf : df < 8) (hdr : dr < 8) (hDK : 1 ≤ DK) (td : Nat) {f : Nat} (hf : f < 8) :
    FPth7 (fileS DK F R df dr td f) (colOf u f) (enc (kF u DK df dr f)) (Bix u F R f) (enc (kF u DK df dr (f + 1))) (Bix u F R (f + 1))
      ((List.range 8).map (gw7 u DK F R df dr td f)).prod := by
  refine file_pth7 h.hR (T := fun r => ⟨kmP F R f r, (List.range (if f = df then 2 else 8)).map (cellT DK F R df dr td f r)⟩) rfl rfl rfl
    (Jc := fun r => enc (kb u DK df dr f r)) ?_ ?_ fun r hr n => cell7 h hdf hdr hDK td n hf hr
  · show enc (kb u DK df dr f 0) ∈ ((List.range 8).map fun j => if f = df then (if j = liveL DK df dr f then [0] else []) else [j]).getD _ []
    rw [getD_range_map _ _ (enc_lt _)]
    by_cases hF : f = df
    · subst hF
      rw [ite_eq_left rfl, kF_king, ite_eq_left rfl, kb_king_zero]; exact List.mem_singleton.2 rfl
    · rw [ite_eq_right hF, enc_congr fun t _ => kb_zero hF t]; exact List.mem_singleton.2 rfl
  · show (if f = df then _ else _ : List (Option Nat)).getD (enc (kb u DK df dr f 8)) none = _
    by_cases hF : f = df
    · subst hF
      rw [ite_eq_left rfl, kb_king_eight hdr, kF_right]; rfl
    · rw [ite_eq_right hF, enc_congr fun t ht => kb_eight hdr hF ht]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (enc_lt _)]
      show (if _ then _ else _) = _
      exact ite_eq_left (List.contains_iff_mem.2 (kF_mem _))
end

/-- Weight of a shape. -/
def gA7 (u : Nat → Nat → Sh) (DK F R df dr td : Nat) : Nat := ((List.range 8).map fun f => ((List.range 8).map (gw7 u DK F R df dr td f)).prod).prod

/-- The sum over a selection of shapes, at most one checker. -/
theorem shapesS (DK F R df dr td : Nat) (hdf : df < 8) (hdr : dr < 8) (hDK : 1 ≤ DK) (H : PS → Nat → Nat) (Q : List (List Sh) → Bool)
    (g : List (List Sh) → Nat)
    (h : ∀ l ∈ pi (List.replicate 8 Cols), Q l = true → ∃ u : Nat → Nat → Sh, cols u = l ∧ Shp u F R df dr ∧
      g l ≤ gA7 u DK F R df dr td * H (pst u 8) (Bix u F R 8)) :
    S (pi (List.replicate 8 Cols)) (fun l => if Q l then g l else 0) ≤
      S (List.range 8) fun s => VF7 H (fileS DK F R df dr td) 8 ⟨0, 0, 0, 0⟩ 0 s :=
  shapes_le7 F R _ (fun d _ => by simp [fileS]) H Q g fun l hl hq => by
    obtain ⟨u, h1, h2, h3⟩ := h l hl hq
    exact ⟨u, fun f => enc (kF u DK df dr f), _, h1, kF_zero, fun d hd => file7 h2 hdf hdr hDK td hd, h3⟩

end Chess.R7
