import ChessBound.R5Shape
import ChessBound.CheckSpec
/-!
# Classes of squares and attacks on the kings
-/

namespace Chess.R5
open Count

/-- The square on file `f`, rank `r`. -/
def qs (f r : Nat) : Sq := ⟨8 * (r % 8) + f % 8, by omega⟩

/-- The shape of a board, seen with a white king as `M`'s king. -/
def ub (b : Board) (f r : Nat) : Sh := shOf .white (b (qs f r))

theorem qs_inj {f r f' r' : Nat} (hf : f < 8) (hr : r < 8) (hf' : f' < 8) (hr' : r' < 8)
    (h : qs f r = qs f' r') : f = f' ∧ r = r' := by
  have := congrArg Fin.val h
  simp only [qs] at this; omega

theorem qs_surj (s : Sq) : ∃ f < 8, ∃ r < 8, s = qs f r :=
  ⟨s.val % 8, by omega, s.val / 8, by omega, Fin.ext (by simp only [qs]; omega)⟩

theorem shift_qs {f r f' r' : Nat} (hf : f < 8) (hr : r < 8) (hf' : f' < 8) (hr' : r' < 8) {d : Int × Int}
    (h1 : (f : Int) + d.1 = f') (h2 : (r : Int) + d.2 = r') : shift (qs f r) d = some (qs f' r') := by
  have e1 : file (qs f r) = f := by simp only [file, qs]; omega
  have e2 : rank (qs f r) = r := by simp only [rank, qs]; omega
  unfold shift mkSq
  rw [e1, e2, h1, h2, dite_cond_eq_true (eq_true ⟨by omega, by omega, by omega, by omega⟩)]
  congr 1
  apply Fin.ext
  simp only [qs]; omega

theorem shift_qs' {f r : Nat} (hf : f < 8) (hr : r < 8) {d : Int × Int} {s : Sq} (h : shift (qs f r) d = some s) :
    ∃ f' < 8, ∃ r' < 8, s = qs f' r' ∧ (f : Int) + d.1 = f' ∧ (r : Int) + d.2 = r' := by
  have e1 : file (qs f r) = f := by simp only [file, qs]; omega
  have e2 : rank (qs f r) = r := by simp only [rank, qs]; omega
  unfold shift mkSq at h
  rw [e1, e2] at h
  split at h
  · rename_i hh
    cases h
    refine ⟨((f : Int) + d.1).toNat, by omega, ((r : Int) + d.2).toNat, by omega, ?_, by omega, by omega⟩
    apply Fin.ext
    simp only [qs]; omega
  · cases h

theorem ub_e {b : Board} {f r : Nat} (h : ub b f r = .e) : b (qs f r) = none := shOf_e h

theorem opn_all {u : Nat → Nat → Sh} {F R : Nat} {δ : Bool} {t i : Nat} (h : opn u F R δ t i = true) :
    ∀ j, 1 ≤ j → j ≤ i → ∀ y, rk R t j = some y → u (fl' F δ j) y = .e := by
  induction i with
  | zero => intro j h1 h2; omega
  | succ i ih =>
    simp only [opn, Bool.and_eq_true] at h
    intro j h1 h2 y hy
    by_cases hj : j = i + 1
    · subst hj
      rw [hy] at h
      exact of_decide_eq_true h.2
    · exact ih h.1 j h1 (by omega) y hy

theorem vert_all {u : Nat → Nat → Sh} {F x y : Nat} (h : vert u F x y = true) :
    ∀ z < 8, x ≤ z → z < y → u F z = .e := by
  intro z hz h1 h2
  have := List.all_eq_true.1 h z (List.mem_range.2 hz)
  simpa [h1, h2] using this

/-- Sliding kinds on a line of the class. -/
theorem slid_o {kd : Kind} {d : Int × Int} (h : hits .o kd = true) (hd : d ∈ rookDirs) : Slid kd d := by
  cases kd <;> simp [hits] at h
  · exact .inl ⟨.inl rfl, hd⟩
  · exact .inl ⟨.inr rfl, hd⟩

theorem slid_g {kd : Kind} {d : Int × Int} (h : hits .g kd = true) (hd : d ∈ bishopDirs) : Slid kd d := by
  cases kd <;> simp [hits] at h
  · exact .inr ⟨.inl rfl, hd⟩
  · exact .inr ⟨.inr rfl, hd⟩

theorem knight_dir {x y : Int} (h1 : x = 1 ∨ x = -1 ∨ x = 2 ∨ x = -2) (h2 : (x = 1 ∨ x = -1) → y = 2 ∨ y = -2)
    (h3 : (x = 2 ∨ x = -2) → y = 1 ∨ y = -1) : (x, y) ∈ knightDirs := by
  have : ((x = 1 ∨ x = -1) ∧ (y = 2 ∨ y = -2)) ∨ ((x = 2 ∨ x = -2) ∧ (y = 1 ∨ y = -1)) := by omega
  rcases this with ⟨rfl | rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl | rfl⟩ <;> decide

theorem mul_two {x y : Nat} (h : x * y = 2) : (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1) := by
  have hx : x ≤ 2 := Nat.le_of_dvd (by decide) ⟨y, h.symm⟩
  have : x = 0 ∨ x = 1 ∨ x = 2 := by omega
  rcases this with rfl | rfl | rfl <;> omega

theorem knight_hit {F R f r : Nat} (hF : F < 8) (hR : R < 8) (hf : f < 8) (hr : r < 8)
    (h : absd f F * absd r R = 2) : ∃ d ∈ knightDirs, shift (qs F R) d = some (qs f r) := by
  refine ⟨((f : Int) - F, (r : Int) - R), ?_, shift_qs hF hR hf hr (by dsimp only; omega) (by dsimp only; omega)⟩
  have := mul_two h
  unfold absd at this
  apply knight_dir <;> omega

/-- An officer whose class at `M`'s king fits its kind attacks the king. -/
theorem mcls_hits {b : Board} {F R f r : Nat} (hF : F < 8) (hR : R < 8) (hf : f < 8) (hr : r < 8)
    (hne : ¬(f = F ∧ r = R)) {c : Color} {kd : Kind} (h : hits (mcls (ub b) F R f r) kd = true) :
    Hits b c (qs F R) (qs f r) kd := by
  unfold mcls at h
  split at h
  · rename_i hfF
    subst hfF
    by_cases hv : (if r < R then vert (ub b) f (r + 1) R else vert (ub b) f (R + 1) r) = true
    · rw [ite_eq_left hv] at h
      by_cases hrR : r < R
      · rw [ite_eq_left hrR] at hv
        refine .inr (.inr (.inr ⟨(0, -1), ((R - r : Nat) : Int), slid_o h (by decide), ⟨by omega, by omega⟩, ?_, ?_⟩))
        · exact shift_qs hf hR hf hr (by simp) (by simp only; omega)
        · intro j h1 h2 s hs
          obtain ⟨f', hf', r', hr', rfl, e1, e2⟩ := shift_qs' hf hR hs
          simp only at e1 e2
          obtain rfl : f' = f := by omega
          exact ub_e (vert_all hv r' hr' (by omega) (by omega))
      · rw [ite_eq_right hrR] at hv
        refine .inr (.inr (.inr ⟨(0, 1), ((r - R : Nat) : Int), slid_o h (by decide), ⟨by omega, by omega⟩, ?_, ?_⟩))
        · exact shift_qs hf hR hf hr (by simp) (by simp only; omega)
        · intro j h1 h2 s hs
          obtain ⟨f', hf', r', hr', rfl, e1, e2⟩ := shift_qs' hf hR hs
          simp only at e1 e2
          obtain rfl : f' = f := by omega
          exact ub_e (vert_all hv r' hr' (by omega) (by omega))
    · rw [ite_eq_right hv] at h
      cases kd <;> simp [hits] at h
  · rename_i hfF
    cases hl : lineOf F R f r with
    | none =>
      rw [hl] at h
      dsimp only at h
      split at h
      · rename_i hk
        obtain ⟨d, h1, h2⟩ := knight_hit hF hR hf hr hk
        have : kd = .knight := by cases kd <;> simp [hits] at h ⊢
        exact .inl ⟨this, d, h1, h2⟩
      · cases kd <;> simp [hits] at h
    | some t =>
      rw [hl] at h
      dsimp only at h
      split at h
      · rename_i ho
        have hall := opn_all ho
        -- the direction
        let sx : Int := if F < f then 1 else -1
        let sy : Int := if t = 2 then 1 else if t = 1 then 0 else -1
        obtain ⟨ht, hrk, _⟩ := lineOf_rk F R hfF hr hl
        have hi1 : 1 ≤ absd f F := by unfold absd; omega
        have hi7 : absd f F ≤ 7 := by unfold absd; omega
        have hsl : Slid kd (sx, sy) := by
          by_cases h1 : t = 1
          · rw [ite_eq_left h1] at h
            apply slid_o h
            have : sy = 0 := by simp only [sy]; rw [ite_eq_right (by omega), ite_eq_left h1]
            rw [this]; simp only [sx]; split <;> decide
          · rw [ite_eq_right h1] at h
            apply slid_g h
            simp only [sx, sy]
            rw [ite_eq_right h1]
            split <;> split <;> decide
        have hsy : (t = 0 ∧ sy = -1) ∨ (t = 1 ∧ sy = 0) ∨ (t = 2 ∧ sy = 1) := by
          have : t = 0 ∨ t = 1 ∨ t = 2 := by omega
          rcases this with h | h | h
          · left; exact ⟨h, by simp only [sy, h]; rfl⟩
          · right; left; exact ⟨h, by simp only [sy, h]; rfl⟩
          · right; right; exact ⟨h, by simp only [sy, h]; rfl⟩
        have hry : (R : Int) + absd f F * sy = r := by
          rcases hsy with ⟨h0, h0'⟩ | ⟨h0, h0'⟩ | ⟨h0, h0'⟩ <;> rw [h0'] <;> rw [h0] at hrk
          · simp only [rk] at hrk; split at hrk <;> cases hrk
            omega
          · simp only [rk] at hrk; cases hrk; omega
          · simp only [rk] at hrk; split at hrk <;> cases hrk
            omega
        refine .inr (.inr (.inr ⟨(sx, sy), (absd f F : Nat), hsl, ⟨by omega, by omega⟩, ?_, ?_⟩))
        · refine shift_qs hF hR hf hr ?_ hry
          simp only [sx]; unfold absd; split <;> omega
        · intro j h1 h2 s hs
          obtain ⟨f', hf', r', hr', rfl, e1, e2⟩ := shift_qs' hF hR hs
          simp only at e1 e2
          obtain ⟨j, rfl⟩ : ∃ k : Nat, j = k := ⟨j.toNat, by omega⟩
          have hfl : fl' F (decide (F < f)) j = f' := by
            unfold fl'
            by_cases h3 : F < f
            · simp only [sx, ite_eq_left h3] at e1
              simp only [decide_eq_true h3, ite_true]; omega
            · simp only [sx, ite_eq_right h3] at e1
              simp only [decide_eq_false h3, Bool.false_eq_true, ite_false]; omega
          have hrj : rk R t j = some r' := by
            rcases hsy with ⟨h0, h0'⟩ | ⟨h0, h0'⟩ | ⟨h0, h0'⟩ <;> rw [h0'] at e2 <;> rw [h0]
            · simp only [rk]; rw [ite_eq_left (by omega)]; congr 1; omega
            · simp only [rk]; congr 1; omega
            · simp only [rk]; rw [ite_eq_left (by omega)]; congr 1; omega
          have := hall j (by omega) (by omega) r' hrj
          rw [hfl] at this
          exact ub_e this
      · cases kd <;> simp [hits] at h

/-- The same for `D`'s king and the near squares. -/
theorem dcls_hits {b : Board} {F R f r : Nat} (hF : F < 8) (hR : R < 8) (hf : f < 8) (hr : r < 8)
    (hne : ¬(f = F ∧ r = R)) {c : Color} {kd : Kind} (h : hits (dcls F R f r) kd = true) :
    Hits b c (qs F R) (qs f r) kd ∧ nearSq (qs F R) (qs f r) = true := by
  unfold dcls at h
  split at h
  · rename_i hn
    have hs : shift (qs F R) ((f : Int) - F, (r : Int) - R) = some (qs f r) :=
      shift_qs hF hR hf hr (by dsimp only; omega) (by dsimp only; omega)
    have hd : ((f : Int) - F, (r : Int) - R) ∈ (if f = F ∨ r = R then rookDirs else bishopDirs) := by
      unfold absd at hn
      have h1 : (f : Int) - F = 0 ∨ (f : Int) - F = 1 ∨ (f : Int) - F = -1 := by omega
      have h2 : (r : Int) - R = 0 ∨ (r : Int) - R = 1 ∨ (r : Int) - R = -1 := by omega
      split
      · rename_i h3
        have : ((f : Int) - F = 0 ∧ (r : Int) - R ≠ 0) ∨ ((f : Int) - F ≠ 0 ∧ (r : Int) - R = 0) := by omega
        rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> rw [h1, h2] at this ⊢ <;>
          first | decide | (exfalso; omega)
      · rename_i h3
        have : (f : Int) - F ≠ 0 ∧ (r : Int) - R ≠ 0 := by omega
        rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> rw [h1, h2] at this ⊢ <;>
          first | decide | (exfalso; omega)
    constructor
    · refine .inr (.inr (.inr ⟨((f : Int) - F, (r : Int) - R), 1, ?_, ⟨by decide, by decide⟩, ?_, ?_⟩))
      · by_cases h3 : f = F ∨ r = R
        · rw [ite_eq_left h3] at h hd; exact slid_o h hd
        · rw [ite_eq_right h3] at h hd; exact slid_g h hd
      · rw [Int.one_mul, Int.one_mul]; exact hs
      · intro j h1 h2; omega
    · unfold nearSq
      rw [List.any_eq_true]
      refine ⟨_, List.mem_append_left _ ?_, by rw [hs]; simp⟩
      unfold kingDirs
      split at hd
      · exact List.mem_append_left _ hd
      · exact List.mem_append_right _ hd
  · split at h
    · rename_i hk
      obtain ⟨d, h1, h2⟩ := knight_hit hF hR hf hr hk
      have : kd = .knight := by cases kd <;> simp [hits] at h ⊢
      refine ⟨.inl ⟨this, d, h1, h2⟩, ?_⟩
      unfold nearSq
      rw [List.any_eq_true]
      exact ⟨d, List.mem_append_right _ h1, by rw [h2]; simp⟩
    · cases kd <;> simp [hits] at h

end Chess.R5
