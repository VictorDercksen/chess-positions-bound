import ChessBound.R5SymK
import ChessBound.CheckPatFacts
/-!
# The exact rule for checks on a board, mirror and color flip
-/

namespace Chess.R7
open Count R5 DC

/-- The side `c` has moved: at most one of its men gives check (sliders further than `DK` ignored). -/
def One (DK : Nat) (c : Color) (b : Board) : Prop :=
  ∀ k x y, b k = some ⟨c.opp, .king⟩ → atkFrom b c k x = true → within b DK k x = true → atkFrom b c k y = true → within b DK k y = true → x = y

/-- Two men of a pattern give check, and no other one. -/
def Two (DK : Nat) (c : Color) (b : Board) : Prop :=
  ∀ k, b k = some ⟨c.opp, .king⟩ → ∃ q ∈ pats DK (side c k),
    (∀ s ∈ q.empty (side c k), b (side c s) = none) ∧ (∃ kd ∈ q.kx, b (side c q.x) = some ⟨c, kd⟩) ∧
    (∃ kd ∈ q.ky (side c k), b (side c q.y) = some ⟨c, kd⟩) ∧
    ∀ z, atkFrom b c k z = true → within b DK k z = true → z = side c q.x ∨ z = side c q.y

def Rul (DK : Nat) (c : Color) (b : Board) : Prop := One DK c b ∨ Two DK c b

theorem opp_opp' (c : Color) : c.opp.opp = c := by cases c <;> rfl

theorem rul_of {DK : Nat} {p : Position} (h : S1 DK p ∨ S2 DK p) : Rul DK p.turn.opp p.board := by
  rcases h with h | h
  · left; intro k x y hk
    rw [opp_opp'] at hk
    exact fun h1 h2 h3 h4 => h.unique hk h1 h2 h3 h4
  · right; intro k hk
    rw [opp_opp'] at hk
    exact h.pattern hk

theorem within_eq {b : Board} {DK : Nat} {k x k' x' : Sq} (g : R5.Sy) (hx : b x' = none ↔ g.act b x = none)
    (hv : ∀ c kd, g.act b x = some ⟨c, kd⟩ → b x' = some ⟨g.κ c, kd⟩) (hd : distK k' x' = distK k x) :
    within b DK k' x' = within (g.act b) DK k x := by
  unfold within
  cases h : g.act b x with
  | none => rw [hx.2 h]
  | some p => obtain ⟨c, kd⟩ := p; rw [hv c kd h, hd]

theorem dist_mir (k x : Sq) : distK (mir.σ k) (mir.σ x) = distK k x := distK_mirF k x
theorem dist_flp (k x : Sq) : distK (flp.σ k) (flp.σ x) = distK k x := by
  unfold distK file rank flp
  simp only
  omega

theorem within_act {g : R5.Sy} (hg : g.OK) (hd : ∀ k x, distK (g.σ k) (g.σ x) = distK k x) {b : Board} {DK : Nat} {k x : Sq} :
    within b DK (g.σ k) (g.σ x) = within (g.act b) DK k x :=
  within_eq g (act_none hg).symm (fun _ _ h => (act_some hg).1 h) (hd k x)

theorem one_act {g : R5.Sy} (hg : g.OK) (hd : ∀ k x, distK (g.σ k) (g.σ x) = distK k x) {b : Board} {DK : Nat} {c : Color}
    (h : One DK (g.κ c) b) : One DK c (g.act b) := by
  intro k x y hk h1 h2 h3 h4
  have hk' := (act_some hg).1 hk
  rw [hg.opp] at hk'
  have := h _ _ _ hk' (atk_back hg h1) (by rw [within_act hg hd]; exact h2) (atk_back hg h3) (by rw [within_act hg hd]; exact h4)
  have := congrArg g.σ this
  rwa [hg.σσ, hg.σσ] at this

theorem side_mir (c : Color) (s : Sq) : side c (mir.σ s) = mir.σ (side c s) := by
  cases c
  · rfl
  · apply Fin.ext; simp only [side, flipR, mir]; omega

theorem side_flp (c : Color) (s : Sq) : side c.opp s = flp.σ (side c s) := by
  cases c
  · rfl
  · apply Fin.ext; simp only [side, flipR, flp, Color.opp]; omega

theorem ky_mir (K : Sq) (q : DC.Pat) : q.mir.ky (mirF K) = q.ky K := by
  obtain ⟨t, x, y⟩ := q
  cases t <;> first | rfl | exact kindsAt_mirF K y

theorem shift_mir (s : Sq) (d : Int × Int) : shift (mirF s) (-d.1, d.2) = (shift s d).map mirF := mir_ok.sh s d

theorem betw_mir (K x s : Sq) (h : s ∈ betw (mirF K) (mirF x)) : mirF s ∈ betw K x := by
  unfold betw at h ⊢
  simp only [List.mem_flatMap] at h ⊢
  obtain ⟨d, hd, m, hm, h⟩ := h
  have hd' : (-d.1, d.2) ∈ kingDirs := by
    have : ∀ d ∈ kingDirs, ((-d.1, d.2) : Int × Int) ∈ kingDirs := by decide
    exact this d hd
  refine ⟨_, hd', m, hm, ?_⟩
  have inv : ∀ s, mirF (mirF s) = s := mir_ok.σσ
  have key : ∀ j t, shift (mirF K) (j * d.1, j * d.2) = some t → shift K (j * -d.1, j * d.2) = some (mirF t) := by
    intro j t ht
    have := shift_mir (mirF K) (j * d.1, j * d.2)
    rw [ht, inv] at this
    simpa [Int.mul_neg] using this
  split at h
  · rename_i h1
    have h1 := key _ _ (by simpa using h1)
    rw [inv] at h1
    rw [ite_eq_left (by simpa using h1)]
    simp only [List.mem_filterMap] at h ⊢
    obtain ⟨j, hj, h⟩ := h
    exact ⟨j, hj, key _ _ h⟩
  · cases h

theorem two_mir {b : Board} {DK : Nat} {c : Color} (h : Two DK c b) : Two DK c (mir.act b) := by
  intro k hk
  have hk' := (act_some mir_ok).1 hk
  obtain ⟨q, h1, h2, ⟨kx, h3, h4⟩, ⟨ky, h5, h6⟩, h7⟩ := h _ hk'
  rw [side_mir] at h1 h2 h5
  have inv : ∀ s, mir.σ (mir.σ s) = s := mir_ok.σσ
  have hK : mirF (mir.σ (side c k)) = side c k := inv _
  refine ⟨q.mir, by have := pats_mir h1; rwa [hK] at this, fun s hs => ?_, ⟨kx, h3, ?_⟩, ⟨ky, ?_, ?_⟩, fun z hz hw => ?_⟩
  · rw [act_none mir_ok, ← side_mir]
    apply h2
    unfold Pat.empty at hs ⊢
    rcases List.mem_append.1 hs with hs | hs
    · apply List.mem_append_left
      refine betw_mir _ _ _ ?_
      rw [hK]; exact hs
    · apply List.mem_append_right
      refine betw_mir _ _ _ ?_
      rw [hK]; exact hs
  · apply (act_some mir_ok).2
    show b (mir.σ (side c (mir.σ q.x))) = _
    rw [side_mir, inv]; exact h4
  · have := ky_mir (mir.σ (side c k)) q
    rw [hK] at this; rw [this]; exact h5
  · apply (act_some mir_ok).2
    show b (mir.σ (side c (mir.σ q.y))) = _
    rw [side_mir, inv]; exact h6
  · have := h7 _ (atk_back mir_ok hz) (by rw [within_act mir_ok dist_mir]; exact hw)
    have e : ∀ x, mir.σ z = side c x → z = side c (mir.σ x) := by
      intro x hx; rw [side_mir, ← hx, inv]
    exact this.imp (e _) (e _)

theorem two_flp {b : Board} {DK : Nat} {c : Color} (h : Two DK c b) : Two DK c.opp (flp.act b) := by
  intro k hk
  have inv : ∀ s, flp.σ (flp.σ s) = s := flp_ok.σσ
  have hκ : flp.κ c.opp = c := by cases c <;> rfl
  have hk' := (act_some flp_ok).1 hk
  rw [show flp.κ c.opp.opp = c.opp by cases c <;> rfl] at hk'
  have hs : side c.opp k = side c (flp.σ k) := by
    cases c
    · rfl
    · apply Fin.ext; simp only [side, flipR, flp, Color.opp]; omega
  obtain ⟨q, h1, h2, ⟨kx, h3, h4⟩, ⟨ky, h5, h6⟩, h7⟩ := h _ hk'
  rw [← hs] at h1 h2 h5
  refine ⟨q, h1, fun s hs => ?_, ⟨kx, h3, ?_⟩, ⟨ky, h5, ?_⟩, fun z hz hw => ?_⟩
  · rw [act_none flp_ok, side_flp, inv]; exact h2 s hs
  · apply (act_some flp_ok).2; rw [side_flp, inv, hκ]; exact h4
  · apply (act_some flp_ok).2; rw [side_flp, inv, hκ]; exact h6
  · have h8 := atk_back flp_ok hz
    rw [hκ] at h8
    have := h7 _ h8 (by rw [within_act flp_ok dist_flp]; exact hw)
    have e : ∀ x, flp.σ z = side c x → z = side c.opp x := by
      intro x hx; rw [side_flp, ← hx, inv]
    exact this.imp (e _) (e _)

theorem rul_mir {b : Board} {DK : Nat} {c : Color} (h : Rul DK c b) : Rul DK c (mir.act b) :=
  h.imp (one_act mir_ok dist_mir) two_mir

theorem rul_flp {b : Board} {DK : Nat} {c : Color} (h : Rul DK c b) : Rul DK c.opp (flp.act b) :=
  h.imp (fun h => one_act flp_ok dist_flp (by rw [show flp.κ c.opp = c by cases c <;> rfl]; exact h)) two_flp

/-- Boards in normal form with Black's king on files a to d, with the exact rule for checks. -/
def Half7 (DK : Nat) (b : Board) : Prop := Half b ∧ Rul DK .white b

theorem half_total7 {DK N : Nat} (h : CardLE (Half7 DK) N) (c : Color) : CardLE (fun b => GB c b ∧ Rul DK c b) (2 * N) := by
  have h1 : CardLE (fun b => GB .white b ∧ Rul DK .white b) (2 * N) := by
    have h2 : CardLE (fun b => (GB .white b ∧ Rul DK .white b) ∧ ∃ df < 4, ∃ dr < 8, b (qs df dr) = some ⟨.black, .king⟩) N :=
      h.mono (fun b hb => ⟨⟨hb.1.1.nrm, hb.2⟩, hb.1.2⟩) (Nat.le_refl _)
    have h3 := CardLE.of_inj (P := fun b => (GB .white b ∧ Rul DK .white b) ∧ ∃ df < 8, 4 ≤ df ∧ ∃ dr < 8, b (qs df dr) = some ⟨.black, .king⟩)
      h2 mir.act (fun b hb => by
        obtain ⟨hb, df, hdf, h4, dr, hdr, hk⟩ := hb
        refine ⟨⟨GB_mir hb.1, rul_mir hb.2⟩, 7 - df, by omega, dr, hdr, (act_some mir_ok).2 ?_⟩
        have : mir.σ (qs (7 - df) dr) = qs df dr := by apply Fin.ext; simp only [mir, qs]; omega
        rw [this]; exact hk) (act_act mir_ok)
    refine (h2.or h3).mono (fun b hb => ?_) (by omega)
    obtain ⟨f, hf, r, hr, hk⟩ := king_at hb.1.inv.blackKing
    by_cases h4 : f < 4
    · exact .inl ⟨hb, f, h4, r, hr, hk⟩
    · exact .inr ⟨hb, f, hf, by omega, r, hr, hk⟩
  cases c with
  | white => exact h1
  | black => exact CardLE.of_inj h1 flp.act (fun b hb => ⟨GB_flp hb.1, rul_flp hb.2⟩) (act_act flp_ok)

end Chess.R7
