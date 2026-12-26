import ChessBound.CountPat
/-!
# From positions to patterns

Every position satisfying `Inv` falls in one of 480 cases: side to move, castling rights and
en passant pawn pair. Each case prescribes the contents of a few squares.
-/

namespace Chess.Count

/-- Case of a position. `ep = some (f, up)`: the pawn that just advanced stands on file `f`,
and an enemy pawn stands on file `f + 1` (`up`) or `f - 1`. -/
structure Case where
  turn : Color
  cas : Castling
  ep : Option (Fin 8 × Bool)
  deriving DecidableEq

def bools : List Bool := [false, true]

def epCases : List (Fin 8 × Bool) :=
  ((List.finRange 8).flatMap fun f => bools.map fun u => (f, u)).filter fun x =>
    if x.2 then x.1.val < 7 else 0 < x.1.val

/-- Cases with a given side to move and given white castling rights. -/
def casesOf (t : Color) (a b : Bool) : List Case :=
  bools.flatMap fun c => bools.flatMap fun d =>
    (none :: epCases.map some).map fun e => ⟨t, ⟨a, b, c, d⟩, e⟩

def cases : List Case :=
  [Color.white, .black].flatMap fun t => bools.flatMap fun a => bools.flatMap fun b =>
    casesOf t a b

theorem forall_cases {p : Case → Prop} (h : ∀ t a b, ∀ k ∈ casesOf t a b, p k) :
    ∀ k ∈ cases, p k := by
  intro k hk
  simp only [cases, List.mem_flatMap] at hk
  obtain ⟨t, _, a, _, b, _, hk⟩ := hk
  exact h t a b k hk

/-- Squares of an en passant configuration for the pawn of color `c`. -/
def epHome (c : Color) (f : Fin 8) : Sq := match c with | .white => sq f 1 | .black => sq f 6
def epTarget (c : Color) (f : Fin 8) : Sq := match c with | .white => sq f 2 | .black => sq f 5
def epLand (c : Color) (f : Fin 8) : Sq := match c with | .white => sq f 3 | .black => sq f 4
def epSide (c : Color) (f : Fin 8) (up : Bool) : Sq :=
  match c with
  | .white => sq (if up then f + 1 else f - 1) 3
  | .black => sq (if up then f + 1 else f - 1) 4

def fixCas (r : Castling) (s : Sq) : Option (Option Piece) :=
  if (r.wk || r.wq) && s == 4 then some (some ⟨.white, .king⟩)
  else if r.wk && s == 7 then some (some ⟨.white, .rook⟩)
  else if r.wq && s == 0 then some (some ⟨.white, .rook⟩)
  else if (r.bk || r.bq) && s == 60 then some (some ⟨.black, .king⟩)
  else if r.bk && s == 63 then some (some ⟨.black, .rook⟩)
  else if r.bq && s == 56 then some (some ⟨.black, .rook⟩)
  else none

def pawnSy : Color → Sy | .white => .w | .black => .b

def Case.pat (k : Case) : Pat where
  fix s :=
    match k.ep with
    | none => fixCas k.cas s
    | some (f, _) =>
      if s == epHome k.turn.opp f || s == epTarget k.turn.opp f then some none
      else fixCas k.cas s
  al s :=
    if rank s = 0 ∨ rank s = 7 then [.h] else
    match k.ep with
    | none => [.h, .w, .b]
    | some (f, u) =>
      if s == epLand k.turn.opp f then [pawnSy k.turn.opp]
      else if s == epSide k.turn.opp f u then [pawnSy k.turn]
      else [.h, .w, .b]

def Case.epSq (k : Case) : Option Sq := k.ep.map fun x => epTarget k.turn.opp x.1

/-- Position `p` belongs to case `k`. -/
def Case.Has (k : Case) (p : Position) : Prop :=
  p.turn = k.turn ∧ p.castling = k.cas ∧ p.ep = k.epSq ∧ k.pat.OK p.board ∧ BoardInv p.board

theorem mem_bools (b : Bool) : b ∈ bools := by cases b <;> simp [bools]

theorem fixCas_ok {p : Position} (h : CastlingInv p) (s : Sq) (v : Option Piece)
    (hv : fixCas p.castling s = some v) : p.board s = v := by
  unfold fixCas at hv
  have hw : (p.castling.wk || p.castling.wq) = true → p.board 4 = some ⟨.white, .king⟩ := by
    intro h1; rw [Bool.or_eq_true] at h1
    rcases h1 with h1 | h1
    · exact (h.wk h1).1
    · exact (h.wq h1).1
  have hb : (p.castling.bk || p.castling.bq) = true → p.board 60 = some ⟨.black, .king⟩ := by
    intro h1; rw [Bool.or_eq_true] at h1
    rcases h1 with h1 | h1
    · exact (h.bk h1).1
    · exact (h.bq h1).1
  repeat' split at hv
  all_goals simp only [Bool.and_eq_true, beq_iff_eq, Option.some.injEq, reduceCtorEq] at *
  all_goals subst hv
  · rename_i h1; rw [h1.2]; exact hw h1.1
  · rename_i h1; rw [h1.2]; exact (h.wk h1.1).2
  · rename_i h1; rw [h1.2]; exact (h.wq h1.1).2
  · rename_i h1; rw [h1.2]; exact hb h1.1
  · rename_i h1; rw [h1.2]; exact (h.bk h1.1).2
  · rename_i h1; rw [h1.2]; exact (h.bq h1.1).2

theorem sy_mem_all (v : Option Piece) : sy v ∈ [Sy.h, .w, .b] := by
  rcases v with _ | ⟨c, k⟩
  · simp [sy]
  · cases c <;> cases k <;> simp [sy]

theorem sy_edge {b : Board} (h : BoardInv b) (s : Sq) (hs : rank s = 0 ∨ rank s = 7) :
    sy (b s) = .h := by
  cases hb : b s with
  | none => rfl
  | some q =>
    obtain ⟨c, k⟩ := q
    cases k
    · have := h.pawnRanks s c hb; omega
    all_goals cases c <;> rfl

def fileOf (s : Sq) : Fin 8 := ⟨s.val % 8, Nat.mod_lt _ (by decide)⟩

/-- The geometry of an en passant configuration. -/
theorem ep_geom (c : Color) (home t land side : Sq) (h1 : rank home = pawnRank c)
    (h2 : shift home (0, fwd c) = some t) (h3 : shift home (0, 2 * fwd c) = some land)
    (h4 : shift land (1, 0) = some side ∨ shift land (-1, 0) = some side) :
    ∃ x ∈ epCases, home = epHome c x.1 ∧ t = epTarget c x.1 ∧ land = epLand c x.1 ∧
      side = epSide c x.1 x.2 := by
  have key : ∀ (c : Color) (home : Sq), rank home = pawnRank c →
      home = epHome c (fileOf home) ∧
      shift home (0, fwd c) = some (epTarget c (fileOf home)) ∧
      shift home (0, 2 * fwd c) = some (epLand c (fileOf home)) := by
    intro c; cases c <;> decide +kernel
  have key2 : ∀ (c : Color) (f : Fin 8),
      (shift (epLand c f) (1, 0) = if (f, true) ∈ epCases then some (epSide c f true) else none) ∧
      (shift (epLand c f) (-1, 0) = if (f, false) ∈ epCases then some (epSide c f false) else none) := by
    intro c; cases c <;> decide +kernel
  obtain ⟨k1, k2, k3⟩ := key c home h1
  rw [k2] at h2; rw [k3] at h3
  have h2 := Option.some.inj h2
  have h3 := Option.some.inj h3
  generalize fileOf home = f at k1 h2 h3
  obtain ⟨e1, e2⟩ := key2 c f
  rw [← h3, e1, e2] at h4
  rcases h4 with h4 | h4
  · split at h4
    · rename_i hm; exact ⟨_, hm, k1, h2.symm, h3.symm, (Option.some.inj h4).symm⟩
    · cases h4
  · split at h4
    · rename_i hm; exact ⟨_, hm, k1, h2.symm, h3.symm, (Option.some.inj h4).symm⟩
    · cases h4

theorem inv_case {p : Position} (h : Inv p) : ∃ k ∈ cases, k.Has p := by
  have mem : ∀ e ∈ (none :: epCases.map some), (⟨p.turn, p.castling, e⟩ : Case) ∈ cases := by
    intro e he
    obtain ⟨_, t, ⟨a, b, c, d⟩, _⟩ := p
    simp only [cases, casesOf, List.mem_flatMap, List.mem_map]
    exact ⟨t, by cases t <;> simp, a, mem_bools a, b, mem_bools b, c, mem_bools c, d,
      mem_bools d, e, he, rfl⟩
  cases hep : p.ep with
  | none =>
    refine ⟨⟨p.turn, p.castling, none⟩, mem _ (by simp), rfl, rfl, by simp [Case.epSq, hep], ?_,
      h.board⟩
    intro s
    refine ⟨fun v hv => fixCas_ok h.castling s v hv, fun _ => ?_⟩
    simp only [Case.pat]
    split
    · rename_i hs; rw [sy_edge h.board s hs]; simp
    · exact sy_mem_all _
  | some t =>
    obtain ⟨ht, home, land, side, h1, h2, h3, h4, h5, h6, h7⟩ := h.ep t hep
    obtain ⟨x, hx, rfl, rfl, rfl, rfl⟩ := ep_geom _ home t land side h1 h2 h3 h6
    refine ⟨⟨p.turn, p.castling, some x⟩, mem _ (by simp [hx]), rfl, rfl,
      by simp [Case.epSq, hep], ?_, h.board⟩
    intro s
    obtain ⟨f, u⟩ := x
    constructor
    · intro v hv
      simp only [Case.pat] at hv
      split at hv
      · rename_i hs
        simp only [Bool.or_eq_true, beq_iff_eq] at hs
        rw [← Option.some.inj hv]
        rcases hs with rfl | rfl
        · exact h4
        · exact ht
      · exact fixCas_ok h.castling s v hv
    · intro _
      simp only [Case.pat]
      split
      · rename_i hs; rw [sy_edge h.board s hs]; simp
      · split
        · rename_i hs
          simp only [beq_iff_eq] at hs
          rw [hs, h5]
          cases p.turn <;> simp [sy, pawnSy, Color.opp]
        · split
          · rename_i hs
            simp only [beq_iff_eq] at hs
            rw [hs, h7]
            cases p.turn <;> simp [sy, pawnSy]
          · exact sy_mem_all _

theorem case_card (k : Case) (T nf occ kw kb : Nat) (hP : k.pat.Good T nf occ kw kb) :
    CardLE k.Has (patN T nf occ kw kb) := by
  obtain ⟨f, h1, h2⟩ := pat_card k.pat T nf occ kw kb hP
  refine ⟨fun p => f p.board, fun p hp => h1 _ hp.2.2.2, fun p q hp hq hpq => ?_⟩
  have := h2 _ _ hp.2.2.2 hq.2.2.2 hpq
  obtain ⟨b, t, r, e⟩ := p
  obtain ⟨b', t', r', e'⟩ := q
  obtain ⟨p1, p2, p3, _⟩ := hp
  obtain ⟨q1, q2, q3, _⟩ := hq
  simp only at p1 p2 p3 q1 q2 q3 this
  subst p1 p2 p3 q1 q2 q3 this
  rfl

end Chess.Count
