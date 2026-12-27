import ChessBound.R5Board
/-!
# The states of the lines along a shape

For a shape `u` with `M`'s king on `(F, R)`: `bet f r t` says whether line `t` is counted as open before cell `(f, r)`.
-/

namespace Chess.R5
open Count

section
variable (u : Nat → Nat → Sh) (F R : Nat)

/-- Rank of line `t` at distance `i` from the king's file. -/
def rk (t i : Nat) : Option Nat :=
  match t with
  | 0 => if i ≤ R then some (R - i) else none
  | 1 => some R
  | _ => if R + i < 8 then some (R + i) else none

/-- File at distance `i` on the right (`δ`) or on the left. -/
def fl' (δ : Bool) (i : Nat) : Nat := if δ then F + i else F - i

/-- Line `t` is empty up to distance `i`. -/
def opn (δ : Bool) (t : Nat) : Nat → Bool
  | 0 => true
  | i + 1 => opn δ t i && match rk R t (i + 1) with
    | some r => decide (u (fl' F δ (i + 1)) r = .e)
    | none => true

/-- The squares of the king's file with rank in `[x, y)` are empty. -/
def vert (x y : Nat) : Bool := (List.range 8).all fun z => !(decide (x ≤ z) && decide (z < y)) || decide (u F z = .e)

/-- Line `t` crosses the file at distance `i` below rank `r`. -/
def passed (t i r : Nat) : Bool := match rk R t i with | some y => decide (y < r) | none => true

/-- State before cell `(f, r)`. -/
def bet (f r t : Nat) : Bool :=
  if f = F then
    if t = 0 then (if r ≤ R then vert u F r R else vert u F (R + 1) r) else false
  else if F < f then (if passed R t (f - F) r then opn u F R true t (f - F) else opn u F R true t (f - F - 1))
  else (if passed R t (F - f) r then opn u F R false t (F - f - 1) else opn u F R false t (F - f))

/-- Class of an officer on `(f, r)` at `M`'s king. -/
def mcls (f r : Nat) : Fl :=
  if f = F then
    if (if r < R then vert u F (r + 1) R else vert u F (R + 1) r) then .o else .n
  else match lineOf F R f r with
    | some t => if opn u F R (decide (F < f)) t (absd f F - 1) then (if t = 1 then .o else .g) else .n
    | none => if absd f F * absd r R = 2 then .h else .n

theorem lineOf_rk {f r t : Nat} (hf : f ≠ F) (hr : r < 8) (h : lineOf F R f r = some t) :
    t < 3 ∧ rk R t (absd f F) = some r ∧ ∀ s < 3, s ≠ t → rk R s (absd f F) ≠ some r := by
  have hd : 1 ≤ absd f F := by unfold absd; omega
  unfold lineOf at h
  split at h
  · rename_i h1
    cases h
    refine ⟨by decide, by simp only [rk]; rw [ite_eq_left (by omega), h1], fun s hs hst => ?_⟩
    match s, hs with
    | 0, _ => simp only [rk]; split <;> simp <;> omega
    | 1, _ => simp only [rk]; simp; omega
    | 2, _ => exact (hst rfl).elim
  · split at h
    · rename_i h1 h2
      cases h
      refine ⟨by decide, by simp only [rk]; rw [h2], fun s hs hst => ?_⟩
      match s, hs with
      | 0, _ => simp only [rk]; split <;> simp <;> omega
      | 1, _ => exact (hst rfl).elim
      | 2, _ => simp only [rk]; split <;> simp <;> omega
    · split at h
      · rename_i h1 h2 h3
        cases h
        refine ⟨by decide, by simp only [rk]; rw [ite_eq_left (by omega)]; congr 1; omega, fun s hs hst => ?_⟩
        match s, hs with
        | 0, _ => exact (hst rfl).elim
        | 1, _ => simp only [rk]; simp; omega
        | 2, _ => simp only [rk]; split <;> simp <;> omega
      · cases h

theorem lineOf_none {f r s : Nat} (hs : s < 3) (h : lineOf F R f r = none) :
    rk R s (absd f F) ≠ some r := by
  unfold lineOf at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · match s, hs with
        | 0, _ => simp only [rk]; split <;> simp <;> omega
        | 1, _ => simp only [rk]; simp; omega
        | 2, _ => simp only [rk]; split <;> simp <;> omega

/-- A line that does not cross at rank `r` keeps its state there. -/
theorem bet_same {f r s : Nat} (hf : f ≠ F) (h : rk R s (absd f F) ≠ some r) :
    bet u F R f r s = bet u F R f (r + 1) s := by
  have hp : ∀ i, i = absd f F → passed R s i r = passed R s i (r + 1) := by
    rintro i rfl
    unfold passed
    cases hk : rk R s (absd f F) with
    | none => rfl
    | some y =>
      have : y ≠ r := fun e => h (by rw [hk, e])
      simp only [decide_eq_decide]; omega
  unfold bet
  rw [ite_eq_right hf, ite_eq_right hf]
  by_cases h1 : F < f
  · rw [ite_eq_left h1, ite_eq_left h1, hp (f - F) (by unfold absd; omega)]
  · rw [ite_eq_right h1, ite_eq_right h1, hp (F - f) (by unfold absd; omega)]

theorem bet_r {f r t : Nat} (hf : F < f) : bet u F R f r t =
    if passed R t (f - F) r then opn u F R true t (f - F) else opn u F R true t (f - F - 1) := by
  unfold bet; rw [ite_eq_right (by omega : ¬ f = F), ite_eq_left hf]

theorem bet_l {f r t : Nat} (hf : f < F) : bet u F R f r t =
    if passed R t (F - f) r then opn u F R false t (F - f - 1) else opn u F R false t (F - f) := by
  unfold bet; rw [ite_eq_right (by omega : ¬ f = F), ite_eq_right (by omega : ¬ F < f)]

theorem bet_right {f r t : Nat} (hf : F < f) (h : rk R t (absd f F) = some r) :
    bet u F R f r t = opn u F R true t (absd f F - 1) ∧
    bet u F R f (r + 1) t = (opn u F R true t (absd f F - 1) && decide (u f r = .e)) := by
  have e : f - F = absd f F := by unfold absd; omega
  have hd : 1 ≤ absd f F := by unfold absd; omega
  rw [bet_r u F R hf, bet_r u F R hf, e]
  unfold passed
  rw [h]
  constructor
  · simp
  · simp only [Nat.lt_succ_self, decide_true, ite_true]
    obtain ⟨i, hi⟩ : ∃ i, absd f F = i + 1 := ⟨absd f F - 1, by omega⟩
    rw [hi] at h ⊢
    simp only [opn, h, Nat.add_sub_cancel]
    rw [show fl' F true (i + 1) = f by simp only [fl', ite_true]; omega]

theorem bet_left {f r t : Nat} (hf : f < F) (h : rk R t (absd f F) = some r) :
    bet u F R f (r + 1) t = opn u F R false t (absd f F - 1) ∧
    bet u F R f r t = (opn u F R false t (absd f F - 1) && decide (u f r = .e)) := by
  have e : F - f = absd f F := by unfold absd; omega
  have hd : 1 ≤ absd f F := by unfold absd; omega
  rw [bet_l u F R hf, bet_l u F R hf, e]
  unfold passed
  rw [h]
  constructor
  · simp
  · simp only [Nat.lt_irrefl, decide_false, Bool.false_eq_true, ite_false]
    obtain ⟨i, hi⟩ : ∃ i, absd f F = i + 1 := ⟨absd f F - 1, by omega⟩
    rw [hi] at h ⊢
    simp only [opn, h, Nat.add_sub_cancel]
    rw [show fl' F false (i + 1) = f by simp only [fl', Bool.false_eq_true, ite_false]; omega]

theorem vert_down {r : Nat} (hR : R < 8) (h : r < R) :
    vert u F r R = (vert u F (r + 1) R && decide (u F r = .e)) := by
  unfold vert
  rw [Bool.eq_iff_iff]
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_false_iff_not, decide_eq_true_eq, Bool.and_eq_true]
  constructor
  · intro h1
    refine ⟨fun z hz => ?_, ?_⟩
    · rcases h1 z hz with (h | h) | h
      · left; left; omega
      · left; right; omega
      · right; exact h
    · rcases h1 r (by omega) with (h | h) | h
      · omega
      · omega
      · exact h
  · rintro ⟨h1, h2⟩ z hz
    by_cases e : z = r
    · subst e; exact .inr h2
    · rcases h1 z hz with (h | h) | h
      · left; left; omega
      · left; right; exact h
      · right; exact h

theorem vert_up {r : Nat} (hr : r < 8) (h : R < r) :
    vert u F (R + 1) (r + 1) = (vert u F (R + 1) r && decide (u F r = .e)) := by
  unfold vert
  rw [Bool.eq_iff_iff]
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_false_iff_not, decide_eq_true_eq, Bool.and_eq_true]
  constructor
  · intro h1
    refine ⟨fun z hz => ?_, ?_⟩
    · rcases h1 z hz with (h | h) | h
      · left; left; omega
      · left; right; omega
      · right; exact h
    · rcases h1 r (by omega) with (h | h) | h
      · omega
      · omega
      · exact h
  · rintro ⟨h1, h2⟩ z hz
    by_cases e : z = r
    · subst e; exact .inr h2
    · rcases h1 z hz with (h | h) | h
      · left; left; exact h
      · left; right; omega
      · right; exact h

theorem vert_nil (x : Nat) : vert u F x x = true := by
  unfold vert
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
  intro z _; left; omega

/-- Factor of a cell. -/
def ecl (df dr f r : Nat) : Nat :=
  eOf (decide (f = F) || (lineOf F R f r).isSome || decide (absd f F * absd r R = 2)) (dcls df dr f r)

/-- Weight of the contents of `(f, r)`. -/
def gw (df dr f r : Nat) : Nat :=
  match u f r with
  | .m => oOf (ecl F R df dr f r) (mcls u F R f r) (dcls df dr f r)
  | .o => 1
  | .x => 1
  | _ => ecl F R df dr f r

/-- What is used of a shape. -/
structure Shp (df dr : Nat) : Prop where
  hF : F < 8
  hR : R < 8
  king : ∀ f < 8, ∀ r < 8, u f r = .o ↔ f = F ∧ r = R
  other : ∀ f < 8, ∀ r < 8, u f r = .x ↔ f = df ∧ r = dr
  pawn : ∀ f < 8, ∀ r < 8, u f r = .w ∨ u f r = .b → pawnRk r = true
  /-- no black pawn attacks `M`'s king -/
  safe : ∀ f < 8, ∀ r < 8, absd f F = 1 → r = R + 1 → u f r ≠ .b

theorem oOf_g (e : Nat) (d : Fl) : oOf e .g d = oOf e .o d := by cases d <;> rfl

variable {u F R}

theorem cell_trans {df dr : Nat} (h : Shp u F R df dr) (n : Nat) {f r : Nat} (hf : f < 8) (hr : r < 8) :
    Trans (cellAt F R df dr f r) (u f r) (8 * n + enc (bet u F R f r))
      (8 * (n + mm (u f r)) + enc (bet u F R f (r + 1))) (gw u F R df dr f r) := by
  have hk := h.king f hf r hr
  have hx := h.other f hf r hr
  have hp := h.pawn f hf r hr
  by_cases hD : f = df ∧ r = dr
  · -- the other king
    have hu : u f r = .x := hx.2 hD
    have hne : ¬(f = F ∧ r = R) := fun h1 => by have := hk.2 h1; rw [hu] at this; cases this
    unfold cellAt
    rw [ite_eq_left hD]
    simp only [gw, hu, mm]
    simp only [show ((Sh.x = Sh.m) = False) by simp, ite_false, Nat.add_zero]
    by_cases hF : f = F
    · subst hF
      rw [ite_eq_left rfl]
      have hrR : r ≠ R := fun e => hne ⟨rfl, e⟩
      have off : Off 0 (bet u f R f r) (bet u f R f (r + 1)) := by
        intro s _ hs; simp only [bet, ite_true, hs, ite_false]
      by_cases h1 : R < r
      · rw [ite_eq_left h1]
        apply T_dr (by decide) _ _ _ off
        simp only [bet, ite_true]
        rw [ite_eq_right (by omega), vert_up u f R hr h1, hu]; simp
      · rw [ite_eq_right h1]
        apply T_dl (by decide) _ _ _ off
        simp only [bet, ite_true]
        rw [ite_eq_left (by omega), vert_down u f R h.hR (by omega), hu]; simp
    · rw [ite_eq_right hF]
      cases hl : lineOf F R f r with
      | none =>
        exact T_dk _ _ _ fun s hs => bet_same u F R hF (lineOf_none F R hs hl)
      | some t =>
        obtain ⟨ht, h1, h2⟩ := lineOf_rk F R hF hr hl
        have off : Off t (bet u F R f r) (bet u F R f (r + 1)) := fun s hs hst => bet_same u F R hF (h2 s hs hst)
        dsimp only
        by_cases h3 : F < f
        · rw [ite_eq_left h3]
          apply T_dr ht _ _ _ off
          rw [(bet_right u F R h3 h1).2, hu]; simp
        · rw [ite_eq_right h3]
          apply T_dl ht _ _ _ off
          rw [(bet_left u F R (by omega) h1).2, hu]; simp
  · have hux : u f r ≠ .x := fun e => hD (hx.1 e)
    unfold cellAt
    rw [ite_eq_right hD]
    dsimp only
    by_cases hF : f = F
    · subst hF
      rw [ite_eq_left rfl]
      have off : Off 0 (bet u f R f r) (bet u f R f (r + 1)) := by
        intro s _ hs; simp only [bet, ite_true, hs, ite_false]
      by_cases hrR : r = R
      · subst hrR
        rw [ite_eq_left rfl]
        have hu : u f r = .o := hk.2 ⟨rfl, rfl⟩
        simp only [gw, hu, mm]
        simp only [show ((Sh.o = Sh.m) = False) by simp, ite_false, Nat.add_zero]
        have b0 : bet u f r f r 0 = true := by simp only [bet, ite_true, Nat.le_refl]; exact vert_nil u f r
        have b0' : bet u f r f (r + 1) 0 = true := by
          simp only [bet, ite_true]; rw [ite_eq_right (by omega)]; exact vert_nil u f (r + 1)
        apply T_mk
        · exact b0
        · simp [bet]
        · simp [bet]
        · intro s hs
          by_cases h0 : s = 0
          · subst h0; rw [b0, b0']
          · exact off s hs h0
      · rw [ite_eq_right hrR]
        have hu : u f r ≠ .o ∧ u f r ≠ .x := ⟨fun e => hrR (hk.1 e).2, hux⟩
        have he : ecl f R df dr f r = eOf true (dcls df dr f r) := by simp [ecl]
        by_cases h1 : R < r
        · rw [ite_eq_left h1]
          have b1 : bet u f R f r 0 = vert u f (R + 1) r := by
            simp only [bet, ite_true]; rw [ite_eq_right (by omega)]
          have b2 : bet u f R f (r + 1) 0 = vert u f (R + 1) (r + 1) := by
            simp only [bet, ite_true]; rw [ite_eq_right (by omega)]
          have := T_right (by decide : 0 < 3) n (eOf true (dcls df dr f r)) (oOf (eOf true (dcls df dr f r)) .n (dcls df dr f r))
            (oOf (eOf true (dcls df dr f r)) .o (dcls df dr f r)) (pawnRk r) (u f r) _ _ off
            (by rw [b1, b2]; exact vert_up u f R hr h1) hu hp
          refine cast (congrArg _ ?_) this
          unfold gw gy mcls
          rw [he, b1, ite_eq_left rfl, ite_eq_right (by omega : ¬ r < R)]
          cases hy : u f r with
          | m => dsimp only; cases vert u f (R + 1) r <;> rfl
          | _ => rfl
        · rw [ite_eq_right h1]
          have b1 : bet u f R f r 0 = vert u f r R := by
            simp only [bet, ite_true]; rw [ite_eq_left (by omega)]
          have b2 : bet u f R f (r + 1) 0 = vert u f (r + 1) R := by
            simp only [bet, ite_true]; rw [ite_eq_left (by omega)]
          have := T_left (by decide : 0 < 3) n (eOf true (dcls df dr f r)) (oOf (eOf true (dcls df dr f r)) .n (dcls df dr f r))
            (oOf (eOf true (dcls df dr f r)) .o (dcls df dr f r)) (pawnRk r) (u f r) _ _ off
            (by rw [b1, b2]; exact vert_down u f R h.hR (by omega)) hu hp
          refine cast (congrArg _ ?_) this
          unfold gw gy mcls
          rw [he, b2, ite_eq_left rfl, ite_eq_left (by omega : r < R)]
          cases hy : u f r with
          | m => dsimp only; cases vert u f (r + 1) R <;> rfl
          | _ => rfl
    · rw [ite_eq_right hF]
      have hu : u f r ≠ .o ∧ u f r ≠ .x := ⟨fun e => hF (hk.1 e).1, hux⟩
      cases hl : lineOf F R f r with
      | none =>
        dsimp only
        have hs : ∀ s < 3, bet u F R f r s = bet u F R f (r + 1) s := fun s hs =>
          bet_same u F R hF (lineOf_none F R hs hl)
        by_cases hkn : absd f F * absd r R = 2
        · rw [ite_eq_left hkn]
          have := T_fr n (eOf true (dcls df dr f r)) (oOf (eOf true (dcls df dr f r)) .h (dcls df dr f r)) 0 (pawnRk r)
            (u f r) _ _ hs hu hp
          refine cast (congrArg _ ?_) this
          have he : ecl F R df dr f r = eOf true (dcls df dr f r) := by simp [ecl, hkn]
          unfold gw gy mcls
          rw [he, ite_eq_right hF, hl]
          cases hy : u f r with
          | m => dsimp only; rw [ite_eq_left hkn]; rfl
          | _ => rfl
        · rw [ite_eq_right hkn]
          have := T_fr n (eOf false (dcls df dr f r)) (oOf (eOf false (dcls df dr f r)) .n (dcls df dr f r)) 0 (pawnRk r)
            (u f r) _ _ hs hu hp
          refine cast (congrArg _ ?_) this
          have he : ecl F R df dr f r = eOf false (dcls df dr f r) := by simp [ecl, hkn, hF, hl]
          unfold gw gy mcls
          rw [he, ite_eq_right hF, hl]
          cases hy : u f r with
          | m => dsimp only; rw [ite_eq_right hkn]; rfl
          | _ => rfl
      | some t =>
        obtain ⟨ht, h1, h2⟩ := lineOf_rk F R hF hr hl
        have off : Off t (bet u F R f r) (bet u F R f (r + 1)) := fun s hs hst => bet_same u F R hF (h2 s hs hst)
        have he : ecl F R df dr f r = eOf true (dcls df dr f r) := by simp [ecl, hl]
        dsimp only
        have hgw : ∀ b, opn u F R (decide (F < f)) t (absd f F - 1) = b →
            gy (u f r) (eOf true (dcls df dr f r)) (oOf (eOf true (dcls df dr f r)) .n (dcls df dr f r))
              (oOf (eOf true (dcls df dr f r)) .o (dcls df dr f r)) b = gw u F R df dr f r := by
          intro b hb
          unfold gw gy mcls
          rw [he, ite_eq_right hF, hl]
          cases hy : u f r with
          | m =>
            dsimp only; rw [hb]
            cases b
            · rfl
            · simp only [ite_true]; split
              · rfl
              · exact (oOf_g _ _).symm
          | _ => rfl
        by_cases hsp : absd f F = 1 ∧ r = R + 1 ∧ pawnRk r = true
        · rw [ite_eq_left hsp]
          have hb : u f r ≠ .b := h.safe f hf r hr hsp.1 hsp.2.1
          by_cases h3 : F < f
          · rw [ite_eq_left h3]
            have hbt := bet_right u F R h3 h1
            have := T_right ht n (eOf true (dcls df dr f r)) (oOf (eOf true (dcls df dr f r)) .n (dcls df dr f r))
              (oOf (eOf true (dcls df dr f r)) .o (dcls df dr f r)) true (u f r) _ _ off
              (by rw [hbt.1, hbt.2]) hu (fun _ => rfl)
            rw [hbt.1, hgw _ (by rw [decide_eq_true h3])] at this
            exact T_rs this hb
          · rw [ite_eq_right h3]
            have hbt := bet_left u F R (by omega) h1
            have := T_left ht n (eOf true (dcls df dr f r)) (oOf (eOf true (dcls df dr f r)) .n (dcls df dr f r))
              (oOf (eOf true (dcls df dr f r)) .o (dcls df dr f r)) true (u f r) _ _ off
              (by rw [hbt.1, hbt.2]) hu (fun _ => rfl)
            rw [hbt.1, hgw _ (by rw [decide_eq_false h3])] at this
            exact T_ls this hb
        · rw [ite_eq_right hsp]
          by_cases h3 : F < f
          · rw [ite_eq_left h3]
            have hbt := bet_right u F R h3 h1
            have := T_right ht n (eOf true (dcls df dr f r)) (oOf (eOf true (dcls df dr f r)) .n (dcls df dr f r))
              (oOf (eOf true (dcls df dr f r)) .o (dcls df dr f r)) (pawnRk r) (u f r) _ _ off
              (by rw [hbt.1, hbt.2]) hu hp
            rwa [hbt.1, hgw _ (by rw [decide_eq_true h3])] at this
          · rw [ite_eq_right h3]
            have hbt := bet_left u F R (by omega) h1
            have := T_left ht n (eOf true (dcls df dr f r)) (oOf (eOf true (dcls df dr f r)) .n (dcls df dr f r))
              (oOf (eOf true (dcls df dr f r)) .o (dcls df dr f r)) (pawnRk r) (u f r) _ _ off
              (by rw [hbt.1, hbt.2]) hu hp
            rwa [hbt.1, hgw _ (by rw [decide_eq_false h3])] at this
end

end Chess.R5
