import ChessBound.HomePawn
import ChessBound.R9PawC
import ChessBound.R9Fam
/-!
# Assembly of stage C: from the pairs of kings to the reachable positions

A board with at most one checker belongs to the main run (`AK`) or to one of the two pawn runs (`AP`), if no pawn on its home rank gives check.
-/

namespace Chess.R7.W
open Count R5 R6 DC

/-! ## No check by a pawn on its home rank -/

def HomeB (c : Color) (b : Board) : Prop :=
  ∀ k x, b k = some ⟨c.opp, .king⟩ → b x = some ⟨c, .pawn⟩ → rankOf c x = 1 → atkFrom b c k x = false

theorem homeB_of {p : Position} (h : HomeOK p) : HomeB p.turn.opp p.board := by
  intro k x hk hx hr
  rw [opp_opp'] at hk
  apply Bool.eq_false_iff.2
  intro ha
  refine h k x hk hx hr ?_
  obtain ⟨kd, h1, h2⟩ := atkFrom_spec ha
  rw [hx] at h1; cases h1
  rcases h2 with h2 | h2 | h2 | ⟨d, n, h2, _⟩
  · cases h2.1
  · cases h2.1
  · exact h2.2
  · exact absurd rfl h2.kind.2

theorem home_act {g : R5.Sy} (hg : g.OK) (hr : ∀ c x, rankOf (g.κ c) (g.σ x) = rankOf c x) {b : Board} {c : Color} (h : HomeB (g.κ c) b) : HomeB c (g.act b) := by
  intro k x hk hx h1
  apply Bool.eq_false_iff.2
  intro ha
  have hk' := (act_some hg).1 hk
  rw [hg.opp] at hk'
  have := h _ _ hk' ((act_some hg).1 hx) (by rw [hr]; exact h1)
  rw [atk_back hg ha] at this; cases this

theorem home_mir {b : Board} {c : Color} (h : HomeB c b) : HomeB c (R5.mir.act b) := home_act mir_ok (fun c x => by
  show rankOf c _ = _
  cases c <;> simp only [rankOf, R5.mir, rank] <;> omega) h
theorem home_flp {b : Board} {c : Color} (h : HomeB c b) : HomeB c.opp (flp.act b) := home_act flp_ok (fun c x => by
  show rankOf c.opp _ = _
  cases c <;> simp only [rankOf, flp, rank, Color.opp] <;> omega) (by rw [show flp.κ c.opp = c by cases c <;> rfl]; exact h)

/-! ## The runs of a pair -/

theorem swp_b {y : Sh} (h : Ep.swp y = .b) : y = .w := by cases y <;> first | rfl | cases h

/-- A board with at most one checker is in the main run or in a pawn run. -/
theorem split_one {b : Board} {DK F R df dr : Nat} (hb : PosS DK F R df dr b) (hh : HomeB .white b) :
    AK F R df dr (ub b) ∨ ∃ q < 8, fD F R df dr q = true ∧ 3 ≤ dr ∧ AP q (dr - 1) (ub b) := by
  apply Classical.byContradiction
  intro hc
  obtain ⟨h1, h2⟩ := not_or.1 hc
  apply h1
  intro f hf r hr hm hu
  apply Classical.byContradiction
  intro hl
  obtain ⟨hn, hk, hone⟩ := hb
  have hs := shp_board hn hk
  unfold mkK at hm
  rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hm
  rcases hm with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · -- next to `M`'s king
    have h5 : fD F R df dr f = false := by unfold fD; rw [h3]; simp
    have hu : ub b f r = .b := by unfold swW at hu; rw [h5] at hu; exact hu
    unfold fM at h3
    simp only [Bool.and_eq_true, Bool.or_eq_true] at h3
    refine hs.safe f hf r hr ?_ (Nat.eq_of_beq_eq_true h4) hu
    rcases h3.1 with h | h
    · have := Nat.eq_of_beq_eq_true h; unfold absd; omega
    · have := Nat.eq_of_beq_eq_true h; unfold absd; omega
  · have hu : ub b f r = .w := by unfold swW at hu; rw [h3] at hu; exact swp_b hu
    have h4 := Nat.eq_of_beq_eq_true h4
    have h5 := h3
    unfold fD at h5
    simp only [Bool.and_eq_true, Bool.or_eq_true] at h5
    have hq : f = df + 1 ∨ df = f + 1 := h5.1.1.elim (fun h => .inr (Nat.eq_of_beq_eq_true h).symm) fun h => .inl (Nat.eq_of_beq_eq_true h)
    have h6 := Nat.le_of_ble_eq_true h5.1.2
    have h7 : dr ≠ 2 := by
      intro h7
      obtain ⟨a1, _, a3⟩ := pawn_attack (DK := DK) hk.hdf hk.hdr hf hq h4.symm hu
      have := hh _ _ hk.bk a3 (by simp only [rankOf, rank, qs]; omega)
      rw [a1] at this; cases this
    refine h2 ⟨f, hf, h3, by omega, ?_⟩
    rw [show dr - 1 = r by omega]
    refine ⟨hu, ?_⟩
    have e : (wd (colOf (swW (fD F R df dr) (ub b)) f)).length = (wd (colOf (ub b) f)).length := by
      rw [← wd_swW (fD F R df dr) (ub b) f]; unfold fw; split <;> simp
    omega

/-- Is there a pawn run for file `q`? -/
def pwB (F R df dr q : Nat) : Bool := fD F R df dr q && Nat.ble 3 dr

/-- Bound for one pair of kings. -/
def PairW (DK F R df dr c : Nat) : Prop := CardLE (fun b => Nrm b ∧ Kg b F R df dr ∧ Rul DK .white b ∧ HomeB .white b) c

theorem PairW.of {DK F R df dr c1 cl cr c2 c : Nat} (h1 : CardLE (PosA (AK F R df dr) DK F R df dr) c1)
    (hl : ∀ q, df = q + 1 → pwB F R df dr q = true → CardLE (PosA (AP q (dr - 1)) DK F R df dr) cl)
    (hr : pwB F R df dr (df + 1) = true → CardLE (PosA (AP (df + 1) (dr - 1)) DK F R df dr) cr)
    (h2 : CardLE (PosP DK F R df dr) c2) (hc : Nat.ble (c1 + (cl + cr) + c2) c = true) : PairW DK F R df dr c := by
  have hl' : CardLE (fun b => ∃ q, df = q + 1 ∧ pwB F R df dr q = true ∧ PosA (AP q (dr - 1)) DK F R df dr b) cl := by
    cases df with
    | zero => exact (CardLE.false fun b hb => by obtain ⟨q, h, _⟩ := hb; omega).mono (fun _ h => h) (Nat.zero_le _)
    | succ q =>
      by_cases h : pwB F R (q + 1) dr q = true
      · exact (hl q rfl h).mono (fun b hb => by obtain ⟨q', e, _, hb⟩ := hb; cases e; exact hb) (Nat.le_refl _)
      · exact (CardLE.false fun b hb => by obtain ⟨q', e, h', _⟩ := hb; cases e; exact h h').mono (fun _ h => h) (Nat.zero_le _)
  have hr' : CardLE (fun b => pwB F R df dr (df + 1) = true ∧ PosA (AP (df + 1) (dr - 1)) DK F R df dr b) cr := by
    by_cases h : pwB F R df dr (df + 1) = true
    · exact (hr h).mono (fun _ hb => hb.2) (Nat.le_refl _)
    · exact (CardLE.false fun b hb => h hb.1).mono (fun _ h => h) (Nat.zero_le _)
  refine ((h1.or (hl'.or hr')).or h2).mono (fun b hb => ?_) (Nat.le_of_ble_eq_true hc)
  obtain ⟨a1, a2, a3, a4⟩ := hb
  rcases a3 with a3 | a3
  · have hS : PosS DK F R df dr b := ⟨a1, a2, a3⟩
    rcases split_one hS a4 with h | ⟨q, hq, h3, h4, h5⟩
    · exact .inl (.inl ⟨hS, h⟩)
    · have hp : pwB F R df dr q = true := by unfold pwB; rw [h3, Nat.ble_eq_true_of_le h4]; rfl
      unfold fD at h3
      simp only [Bool.and_eq_true, Bool.or_eq_true] at h3
      rcases h3.1.1 with h | h
      · exact .inl (.inr (.inl ⟨q, (Nat.eq_of_beq_eq_true h).symm, hp, hS, h5⟩))
      · have := Nat.eq_of_beq_eq_true h; subst this
        exact .inl (.inr (.inr ⟨hp, hS, h5⟩))
  · exact .inr ⟨a1, a2, a3⟩

/-! ## The total -/

/-- Bounds for all squares of `D`'s king on files a to d: entry `8 df + dr`. -/
def SqW (DK F R : Nat) (cs : List Nat) : Prop := ∀ df < 4, ∀ dr < 8, adjK F R df dr = true ∨ PairW DK F R df dr (cs.getD (8 * df + dr) 0)

def Paw (DK F R : Nat) (cs : List Nat) (i : Nat) : Prop := adjK F R (i / 8) (i % 8) = true ∨ PairW DK F R (i / 8) (i % 8) (cs.getD i 0)

theorem SqW.of {DK F R : Nat} {cs : List Nat} (h : ∀ i < 32, Paw DK F R cs i) : SqW DK F R cs := fun df h1 dr h2 => by
  have := h (8 * df + dr) (by omega)
  unfold Paw at this
  rwa [show (8 * df + dr) / 8 = df by omega, show (8 * df + dr) % 8 = dr by omega] at this

theorem sqW_all {DK : Nat} {L : List (List Nat)} (h : ∀ i < 64, SqW DK (i / 8) (i % 8) (L.getD i [])) : ∀ F < 8, ∀ R < 8, SqW DK F R (L.getD (8 * F + R) []) :=
  fun F h1 R h2 => by
    have := h (8 * F + R) (by omega)
    rwa [show (8 * F + R) / 8 = F by omega, show (8 * F + R) % 8 = R by omega] at this

/-- The conditions for a color. -/
def RulW (DK : Nat) (c : Color) (b : Board) : Prop := Rul DK c b ∧ HomeB c b

theorem square_cardW {DK F R : Nat} {cs : List Nat} (h : SqW DK F R cs) :
    CardLE (fun b => ∃ df < 4, ∃ dr < 8, Nrm b ∧ Kg b F R df dr ∧ RulW DK .white b)
      (S (List.range 4) fun df => S (List.range 8) fun dr => cs.getD (8 * df + dr) 0) := by
  refine (CardLE.exists_mem (List.range 4) _ (P := fun df b => ∃ dr ∈ List.range 8, Nrm b ∧ Kg b F R df dr ∧ RulW DK .white b) fun df hdf =>
    CardLE.exists_mem (List.range 8) _ (P := fun dr b => Nrm b ∧ Kg b F R df dr ∧ RulW DK .white b) fun dr hdr => ?_).mono ?_ (Nat.le_refl _)
  · rcases h df (List.mem_range.1 hdf) dr (List.mem_range.1 hdr) with h1 | h1
    · refine (CardLE.false fun b hb => ?_).mono (fun _ h => h) (Nat.zero_le _)
      rw [not_adj hb.1 hb.2.1] at h1; cases h1
    · exact h1
  · rintro b ⟨df, hdf, dr, hdr, hb⟩
    exact ⟨df, List.mem_range.2 hdf, dr, List.mem_range.2 hdr, hb⟩

theorem half_cardW {DK : Nat} {cs : Nat → Nat → List Nat} (h : ∀ F < 8, ∀ R < 8, SqW DK F R (cs F R)) :
    CardLE (fun b => Half b ∧ RulW DK .white b) (total7 cs) := by
  have h1 : CardLE (fun b => ∃ F ∈ List.range 8, ∃ R ∈ List.range 8, ∃ df < 4, ∃ dr < 8, Nrm b ∧ Kg b F R df dr ∧ RulW DK .white b) (total7 cs) :=
    CardLE.exists_mem (List.range 8) _ fun F hF => CardLE.exists_mem (List.range 8) _ fun R hR =>
      square_cardW (h F (List.mem_range.1 hF) R (List.mem_range.1 hR))
  refine h1.mono (fun b hbd => ?_) (Nat.le_refl _)
  obtain ⟨⟨hn, df, hdf, dr, hdr, hk⟩, hr⟩ := hbd
  obtain ⟨F, hF, R, hR, hw⟩ := king_at hn.inv.whiteKing
  exact ⟨F, List.mem_range.2 hF, R, List.mem_range.2 hR, df, hdf, dr, hdr, hn, ⟨hF, hR, by omega, hdr, hw, hk⟩, hr⟩

theorem rulW_mir {b : Board} {DK : Nat} {c : Color} (h : RulW DK c b) : RulW DK c (R5.mir.act b) := ⟨rul_mir h.1, home_mir h.2⟩
theorem rulW_flp {b : Board} {DK : Nat} {c : Color} (h : RulW DK c b) : RulW DK c.opp (flp.act b) := ⟨rul_flp h.1, home_flp h.2⟩

theorem half_totalW {DK N : Nat} (h : CardLE (fun b => Half b ∧ RulW DK .white b) N) (c : Color) : CardLE (fun b => GB c b ∧ RulW DK c b) (2 * N) := by
  have h1 : CardLE (fun b => GB .white b ∧ RulW DK .white b) (2 * N) := by
    have h2 : CardLE (fun b => (GB .white b ∧ RulW DK .white b) ∧ ∃ df < 4, ∃ dr < 8, b (qs df dr) = some ⟨.black, .king⟩) N :=
      h.mono (fun b hb => ⟨⟨hb.1.1.nrm, hb.2⟩, hb.1.2⟩) (Nat.le_refl _)
    have h3 := CardLE.of_inj (P := fun b => (GB .white b ∧ RulW DK .white b) ∧ ∃ df < 8, 4 ≤ df ∧ ∃ dr < 8, b (qs df dr) = some ⟨.black, .king⟩)
      h2 R5.mir.act (fun b hb => by
        obtain ⟨hb, df, hdf, h4, dr, hdr, hk⟩ := hb
        refine ⟨⟨GB_mir hb.1, rulW_mir hb.2⟩, 7 - df, by omega, dr, hdr, (act_some mir_ok).2 ?_⟩
        have : R5.mir.σ (qs (7 - df) dr) = qs df dr := by apply Fin.ext; simp only [R5.mir, qs]; omega
        rw [this]; exact hk) (act_act mir_ok)
    refine (h2.or h3).mono (fun b hb => ?_) (by omega)
    obtain ⟨f, hf, r, hr, hk⟩ := king_at hb.1.inv.blackKing
    by_cases h4 : f < 4
    · exact .inl ⟨hb, f, h4, r, hr, hk⟩
    · exact .inr ⟨hb, f, hf, by omega, r, hr, hk⟩
  cases c with
  | white => exact h1
  | black => exact CardLE.of_inj h1 flp.act (fun b hb => ⟨GB_flp hb.1, rulW_flp hb.2⟩) (act_act flp_ok)

theorem plain_cardW {DK : Nat} {cs : Nat → Nat → List Nat} (h : ∀ F < 8, ∀ R < 8, SqW DK F R (cs F R)) :
    CardLE (fun p => Plain p ∧ Inv p ∧ NearCheck p ∧ KInv p ∧ (S1 DK p ∨ S2 DK p) ∧ HomeOK p) (4 * total7 cs) := by
  have side : ∀ t : Color, CardLE (fun p => p.turn = t ∧ Plain p ∧ Inv p ∧ NearCheck p ∧ KInv p ∧ (S1 DK p ∨ S2 DK p) ∧ HomeOK p) (2 * total7 cs) := by
    intro t
    obtain ⟨f, h1, h2⟩ := half_totalW (half_cardW h) t.opp
    have hg : ∀ p : Position, (p.turn = t ∧ Plain p ∧ Inv p ∧ NearCheck p ∧ KInv p ∧ (S1 DK p ∨ S2 DK p) ∧ HomeOK p) → GB t.opp p.board ∧ RulW DK t.opp p.board := by
      rintro ⟨b, tu, r, e⟩ ⟨ht, ⟨hr, he⟩, hi, hn, hk, hs, hh⟩
      have hru := rul_of hs
      have hho := homeB_of hh
      simp only at ht hr he; subst ht hr he
      refine ⟨⟨hi.board, hi.safe, ?_, hk⟩, hru, hho⟩
      have : tu.opp.opp = tu := by cases tu <;> rfl
      rw [this]; exact hn
    refine ⟨fun p => f p.board, fun p hp => h1 _ (hg p hp), fun p q hp hq hpq => ?_⟩
    have := h2 _ _ (hg p hp) (hg q hq) hpq
    obtain ⟨b, tu, r, e⟩ := p
    obtain ⟨b', tu', r', e'⟩ := q
    obtain ⟨p1, ⟨p2, p3⟩, _⟩ := hp
    obtain ⟨q1, ⟨q2, q3⟩, _⟩ := hq
    simp only at p1 p2 p3 q1 q2 q3 this
    subst p1 p2 p3 q1 q2 q3 this
    rfl
  refine ((side .white).or (side .black)).mono (fun p hp => ?_) (by omega)
  cases ht : p.turn with
  | white => exact .inl ⟨rfl, hp⟩
  | black => exact .inr ⟨rfl, hp⟩

/-- The number of reachable positions, stage C, with the en passant targets counted with the patterns. -/
theorem reachable_cardW {DK : Nat} {cs : Nat → Nat → List Nat} (h : ∀ F < 8, ∀ R < 8, SqW DK F R (cs F R)) {v : CV} (hv : CasOK v)
    {ce : Nat → Nat → List Nat} (he : ∀ F < 8, ∀ R < 8, Ep.SqE F R (ce F R))
    {N : Nat} (hN : 4 * total7 cs + (2 * castN v + (Ep.epR + 4 * Ep.totalE ce)) ≤ N) : ∃ f : {p : Position // Reachable p} → Fin N, Function.Injective f := by
  refine CardLE.fin (((plain_cardW h).or (Ep.special_card7E hv he)).mono (fun p hp => ?_) hN)
  by_cases h1 : Plain p
  · exact .inl ⟨h1, reachable_inv hp, reachable_near hp, reachable_kinv hp, reachable_S1_or_S2 DK hp, reachable_home hp⟩
  · refine .inr ⟨hp, ?_⟩
    unfold Plain at h1
    by_cases h2 : p.castling = ⟨false, false, false, false⟩
    · exact .inr fun h3 => h1 ⟨h2, h3⟩
    · exact .inl h2

end Chess.R7.W
