import ChessBound.R7CardC
import ChessBound.R7Total
import ChessBound.R5Special
/-!
# Positions with a castling right

The side `M` that has moved is white after a flip of the board. `x`, `y`: rights of `M` and of `D` on the king's and on the queen's side. The king of a side
with a right stands on its home square.
-/

namespace Chess.R7
open Count R5 R6 DC

abbrev Ri := Bool × Bool
def no2 : Ri := (false, false)
def all2 : List Ri := [(false, false), (true, false), (false, true), (true, true)]
theorem mem_all2 (x : Ri) : x ∈ all2 := by obtain ⟨a, b⟩ := x; cases a <;> cases b <;> decide

/-- Squares of the rooks on rank `rk`. -/
def rS (x : Ri) (rk : Nat) : List (Nat × Nat) := (if x.1 then [(7, rk)] else []) ++ if x.2 then [(0, rk)] else []
/-- Squares of the king. -/
def kS (x : Ri) (rk : Nat) : List (Nat × Nat) :=
  if x = no2 then (List.range 8).flatMap fun f => (List.range 8).map fun r => (f, r) else [(4, rk)]

/-- Values: rights of `M` and `D`, square of `M`'s king, square of `D`'s king. -/
abbrev CV := Ri → Ri → Nat → Nat → Nat → Nat → Nat

def CasOK (v : CV) : Prop := ∀ x y, (x ≠ no2 ∨ y ≠ no2) → ∀ p ∈ kS x 0, ∀ q ∈ kS y 7,
  adjK p.1 p.2 q.1 q.2 = true ∨ CardLE (PosR (rS x 0) (rS y 7) p.1 p.2 q.1 q.2) (v x y p.1 p.2 q.1 q.2)

def castN (v : CV) : Nat := S all2 fun x => S all2 fun y => if x = no2 ∧ y = no2 then 0 else
  S (kS x 0) fun p => S (kS y 7) fun q => if adjK p.1 p.2 q.1 q.2 = true then 0 else v x y p.1 p.2 q.1 q.2

/-- Boards of a case. -/
def PosK (x y : Ri) (b : Board) : Prop := Nrm b ∧ Rks (rS x 0) (rS y 7) b ∧
  (x ≠ no2 → b (qs 4 0) = some ⟨.white, .king⟩) ∧ (y ≠ no2 → b (qs 4 7) = some ⟨.black, .king⟩)

theorem king_kS {b : Board} {c : Color} (hc : num b c .king = 1) {x : Ri} {rk : Nat} (hrk : rk < 8) (h : x ≠ no2 → b (qs 4 rk) = some ⟨c, .king⟩) :
    ∃ p ∈ kS x rk, p.1 < 8 ∧ p.2 < 8 ∧ b (qs p.1 p.2) = some ⟨c, .king⟩ := by
  unfold kS
  by_cases hx : x = no2
  · obtain ⟨f, hf, r, hr, hk⟩ := king_at hc
    refine ⟨(f, r), ?_, hf, hr, hk⟩
    rw [ite_eq_left hx, List.mem_flatMap]
    exact ⟨f, List.mem_range.2 hf, List.mem_map.2 ⟨r, List.mem_range.2 hr, rfl⟩⟩
  · rw [ite_eq_right hx]
    exact ⟨(4, rk), List.mem_singleton.2 rfl, (by decide : 4 < 8), hrk, h hx⟩

theorem posK_card {v : CV} (h : CasOK v) {x y : Ri} (hxy : x ≠ no2 ∨ y ≠ no2) :
    CardLE (PosK x y) (S (kS x 0) fun p => S (kS y 7) fun q => if adjK p.1 p.2 q.1 q.2 = true then 0 else v x y p.1 p.2 q.1 q.2) := by
  refine (CardLE.exists_mem (kS x 0) _ (P := fun p b => ∃ q ∈ kS y 7, PosR (rS x 0) (rS y 7) p.1 p.2 q.1 q.2 b) fun p hp =>
    CardLE.exists_mem (kS y 7) (fun q => if adjK p.1 p.2 q.1 q.2 = true then 0 else v x y p.1 p.2 q.1 q.2)
      (P := fun q b => PosR (rS x 0) (rS y 7) p.1 p.2 q.1 q.2 b) fun q hq => ?_).mono ?_ (Nat.le_refl _)
  · by_cases ha : adjK p.1 p.2 q.1 q.2 = true
    · rw [ite_eq_left ha]
      exact CardLE.false fun b hb => by rw [not_adj hb.1 hb.2.1] at ha; cases ha
    · rw [ite_eq_right ha]
      exact (h x y hxy p hp q hq).resolve_left ha
  · rintro b ⟨h1, h2, h3, h4⟩
    obtain ⟨p, hp, p1, p2, p3⟩ := king_kS h1.inv.whiteKing (by decide : 0 < 8) h3
    obtain ⟨q, hq, q1, q2, q3⟩ := king_kS h1.inv.blackKing (by decide : 7 < 8) h4
    exact ⟨p, hp, q, hq, h1, ⟨p1, p2, q1, q2, p3, q3⟩, h2⟩

/-- Castling rights when it is the turn of `t`. -/
def casT (t : Color) (x y : Ri) : Castling := match t with | .black => ⟨x.1, x.2, y.1, y.2⟩ | .white => ⟨y.1, y.2, x.1, x.2⟩

/-- Positions with a right and no en passant target. -/
def CasP (p : Position) : Prop := p.castling ≠ ⟨false, false, false, false⟩ ∧ p.ep = none ∧ Inv p ∧ NearCheck p ∧ KInv p

theorem rks_of {b : Board} {x y : Ri} (h1 : x.1 = true → b 7 = some ⟨.white, .rook⟩) (h2 : x.2 = true → b 0 = some ⟨.white, .rook⟩)
    (h3 : y.1 = true → b 63 = some ⟨.black, .rook⟩) (h4 : y.2 = true → b 56 = some ⟨.black, .rook⟩) : Rks (rS x 0) (rS y 7) b := by
  constructor
  · intro p hp
    unfold rS at hp
    rcases List.mem_append.1 hp with h | h
    · split at h
      · rename_i hx; cases List.mem_singleton.1 h; exact ⟨by decide, by decide, h1 hx⟩
      · cases h
    · split at h
      · rename_i hx; cases List.mem_singleton.1 h; exact ⟨by decide, by decide, h2 hx⟩
      · cases h
  · intro p hp
    unfold rS at hp
    rcases List.mem_append.1 hp with h | h
    · split at h
      · rename_i hx; cases List.mem_singleton.1 h; exact ⟨by decide, by decide, h3 hx⟩
      · cases h
    · split at h
      · rename_i hx; cases List.mem_singleton.1 h; exact ⟨by decide, by decide, h4 hx⟩
      · cases h

theorem ri_ne {x : Ri} (h : x ≠ no2) : x.1 = true ∨ x.2 = true := by
  obtain ⟨a, b⟩ := x; cases a <;> cases b <;> simp [no2] at h ⊢

/-- The board seen from the side that has moved. -/
def sideB (t : Color) (b : Board) : Board := match t with | .black => b | .white => flp.act b

theorem casP_board {t : Color} {x y : Ri} {p : Position} (h : CasP p) (ht : p.turn = t) (hc : p.castling = casT t x y) :
    PosK x y (sideB t p.board) := by
  obtain ⟨_, he, hi, hn, hk⟩ := h
  have hg : GB t.opp p.board := by
    obtain ⟨b, tu, r, e⟩ := p
    simp only at ht; subst ht
    refine ⟨hi.board, hi.safe, ?_, hk⟩
    have : tu.opp.opp = tu := by cases tu <;> rfl
    rw [this]; exact hn
  have c := hi.castling
  cases t with
  | black =>
    refine ⟨hg.nrm, rks_of (fun h => (c.wk ?_).2) (fun h => (c.wq ?_).2) (fun h => (c.bk ?_).2) (fun h => (c.bq ?_).2), fun h => ?_, fun h => ?_⟩
    · rw [hc]; exact h
    · rw [hc]; exact h
    · rw [hc]; exact h
    · rw [hc]; exact h
    · rcases ri_ne h with h | h
      · exact (c.wk (by rw [hc]; exact h)).1
      · exact (c.wq (by rw [hc]; exact h)).1
    · rcases ri_ne h with h | h
      · exact (c.bk (by rw [hc]; exact h)).1
      · exact (c.bq (by rw [hc]; exact h)).1
  | white =>
    have fl : ∀ {s s' : Sq} {k : Color} {kd : Kind}, flp.σ s = s' → p.board s' = some ⟨k.opp, kd⟩ → flp.act p.board s = some ⟨k, kd⟩ := by
      intro s s' k kd e h; exact (act_some flp_ok).2 (by rw [e]; exact h)
    refine ⟨(GB_flp hg).nrm, rks_of (fun h => fl (s' := 63) rfl (c.bk ?_).2) (fun h => fl (s' := 56) rfl (c.bq ?_).2)
      (fun h => fl (s' := 7) rfl (c.wk ?_).2) (fun h => fl (s' := 0) rfl (c.wq ?_).2), fun h => ?_, fun h => ?_⟩
    · rw [hc]; exact h
    · rw [hc]; exact h
    · rw [hc]; exact h
    · rw [hc]; exact h
    · rcases ri_ne h with h | h
      · exact fl (s' := 60) rfl (c.bk (by rw [hc]; exact h)).1
      · exact fl (s' := 60) rfl (c.bq (by rw [hc]; exact h)).1
    · rcases ri_ne h with h | h
      · exact fl (s' := 4) rfl (c.wk (by rw [hc]; exact h)).1
      · exact fl (s' := 4) rfl (c.wq (by rw [hc]; exact h)).1

theorem casT_surj (t : Color) (c : Castling) : ∃ x y, c = casT t x y := by
  obtain ⟨a, b, d, e⟩ := c
  cases t with
  | black => exact ⟨(a, b), (d, e), rfl⟩
  | white => exact ⟨(d, e), (a, b), rfl⟩

theorem casP_turn {v : CV} (h : CasOK v) (t : Color) : CardLE (fun p => CasP p ∧ p.turn = t) (castN v) := by
  refine (CardLE.exists_mem all2 (fun x => S all2 fun y => if x = no2 ∧ y = no2 then 0 else
      S (kS x 0) fun p => S (kS y 7) fun q => if adjK p.1 p.2 q.1 q.2 = true then 0 else v x y p.1 p.2 q.1 q.2)
    (P := fun x p => ∃ y ∈ all2, (CasP p ∧ p.turn = t) ∧ p.castling = casT t x y) fun x _ =>
    CardLE.exists_mem all2 _ (P := fun y p => (CasP p ∧ p.turn = t) ∧ p.castling = casT t x y) fun y _ => ?_).mono ?_ (Nat.le_refl _)
  · by_cases h0 : x = no2 ∧ y = no2
    · rw [ite_eq_left h0]
      refine CardLE.false fun p hp => hp.1.1.1 ?_
      rw [hp.2, h0.1, h0.2]; cases t <;> rfl
    · rw [ite_eq_right h0]
      have h1 : x ≠ no2 ∨ y ≠ no2 := by
        by_cases hx : x = no2
        · exact .inr fun hy => h0 ⟨hx, hy⟩
        · exact .inl hx
      obtain ⟨f, f1, f2⟩ := posK_card h h1
      refine ⟨fun p => f (sideB t p.board), fun p hp => f1 _ (casP_board hp.1.1 hp.1.2 hp.2), fun p q hp hq hpq => ?_⟩
      have := f2 _ _ (casP_board hp.1.1 hp.1.2 hp.2) (casP_board hq.1.1 hq.1.2 hq.2) hpq
      have hb : p.board = q.board := by
        cases t with
        | black => exact this
        | white =>
          have h3 : flp.act (flp.act p.board) = flp.act (flp.act q.board) := congrArg flp.act this
          rwa [act_act flp_ok, act_act flp_ok] at h3
      obtain ⟨b, tu, r, e⟩ := p
      obtain ⟨b', tu', r', e'⟩ := q
      obtain ⟨⟨⟨_, p1, _⟩, p2⟩, p3⟩ := hp
      obtain ⟨⟨⟨_, q1, _⟩, q2⟩, q3⟩ := hq
      simp only at p1 p2 p3 q1 q2 q3 hb
      subst p1 p2 p3 q1 q2 q3 hb
      rfl
  · intro p hp
    obtain ⟨x, y, hc⟩ := casT_surj t p.castling
    exact ⟨x, mem_all2 x, y, mem_all2 y, hp, hc⟩

/-- Positions with a castling right and no en passant target. -/
theorem casP_card {v : CV} (h : CasOK v) : CardLE CasP (2 * castN v) := by
  refine ((casP_turn h .white).or (casP_turn h .black)).mono (fun p hp => ?_) (by omega)
  cases ht : p.turn with
  | white => exact .inl ⟨hp, rfl⟩
  | black => exact .inr ⟨hp, rfl⟩

/-! ## With the en passant positions of `R5Special` -/

/-- Value of the cases with an en passant target and a castling right. -/
def valE (x : Par) : Nat := if x.1 = none then 0 else valS x

/-- An upper bound for all positions with an en passant target. -/
def epN7 : Nat := (224424781247801500730165376068455479444234 + 224421959509127241044391214728266964017396) + 2 * epSpecialN

theorem ep_card7 : CardLE (fun p => Inv p ∧ p.ep ≠ none) epN7 := by
  have hc : cases.all (fun k => decide (k.par.1 = none) == decide (k.ep = none)) = true := by decide +kernel
  have h1 : CardLE (fun p => ∃ k ∈ cases.filter fun k => restQ k.par && k.ep.isSome, k.Has p)
      (224424781247801500730165376068455479444234 + 224421959509127241044391214728266964017396) := by
    refine (CardLE.exists_mem _ (fun k => valS k.par) fun k hk => ?_).mono (fun _ h => h) ?_
    · have h2 := List.mem_filter.1 hk
      rw [Bool.and_eq_true] at h2
      exact valS_card k h2.1 h2.2.1
    · rw [S_filter]
      have h2 : S classes (fun x => x.1 * valE x.2) = 224424781247801500730165376068455479444234 + 224421959509127241044391214728266964017396 := by
        have e0 : S (classesOf (2, none)) (fun x => x.1 * valE x.2) = 0 := by decide +kernel
        have e1 : ∀ c : Color, S (classesOf (14, some c)) (fun x => x.1 * valE x.2) = S (classesOf (14, some c)) fun x => x.1 * valS x.2 := by
          intro c
          apply S_congr; intro x hx
          have h3 : ∀ c ∈ [Color.white, .black], ((classesOf (14, some c)).all fun x => decide (x.2.1 ≠ none)) = true := by decide +kernel
          have h4 := of_decide_eq_true (List.all_eq_true.1 (h3 c (by cases c <;> simp)) x hx)
          unfold valE; rw [ite_eq_right h4]
        unfold classes
        rw [S_append, S_append, e0, e1, e1, rest1, rest2, Nat.zero_add]
      rw [← h2, ← S_cases' valE]
      apply S_mono; intro k hk
      by_cases h3 : (restQ k.par && k.ep.isSome) = true
      · rw [ite_eq_left h3]
        have h4 := beq_iff_eq.1 (List.all_eq_true.1 hc k hk)
        rw [Bool.and_eq_true] at h3
        have h5 : k.ep ≠ none := fun h => by rw [h] at h3; cases h3.2
        have h6 : k.par.1 ≠ none := fun h => by rw [h] at h4; simp [h5] at h4
        unfold valE; rw [ite_eq_right h6]; exact Nat.le_refl _
      · rw [ite_eq_right h3]; exact Nat.zero_le _
  refine (h1.or ((epPos_le .white).or (epPos_le .black))).mono (fun p hp => ?_) (by unfold epN7; omega)
  rcases special_split hp.1 (.inr hp.2) with ⟨k, hk, hh⟩ | h
  · refine .inl ⟨k, List.mem_filter.2 ⟨(List.mem_filter.1 hk).1, ?_⟩, hh⟩
    rw [Bool.and_eq_true]
    refine ⟨(List.mem_filter.1 hk).2, ?_⟩
    cases he : k.ep with
    | some x => rfl
    | none =>
      exfalso; apply hp.2
      rw [hh.2.2.1]; unfold Case.epSq; rw [he]; rfl
  · exact .inr h

/-- The number of reachable positions, from the bounds for the pairs of kings, also with castling rights. -/
theorem reachable_card7C {DK : Nat} {cs : Nat → Nat → List Nat} (h : ∀ F < 8, ∀ R < 8, SqN DK F R (cs F R)) {v : CV} (hv : CasOK v)
    {N : Nat} (hN : 4 * total7 cs + (2 * castN v + epN7) ≤ N) : ∃ f : {p : Position // Reachable p} → Fin N, Function.Injective f := by
  refine CardLE.fin (((plain_card7 h).or ((casP_card hv).or ep_card7)).mono (fun p hp => ?_) hN)
  by_cases h1 : Plain p
  · exact .inl ⟨h1, reachable_inv hp, reachable_near hp, reachable_kinv hp, reachable_S1_or_S2 DK hp⟩
  · by_cases h2 : p.ep = none
    · exact .inr (.inl ⟨fun h3 => h1 ⟨h3, h2⟩, h2, reachable_inv hp, reachable_near hp, reachable_kinv hp⟩)
    · exact .inr (.inr ⟨reachable_inv hp, h2⟩)

end Chess.R7
