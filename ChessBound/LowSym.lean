import ChessBound.LowStep

/-!
# Four images of a position

The board can be reflected from left to right, and it can be turned upside down together with
an exchange of the colours. A quiet move without castling rights stays a quiet move. So one
certificate counts four families at the same time.
-/

namespace Chess.Low

/-- `f`: left and right are exchanged. `r`: the ranks are reversed and the colours exchanged. -/
structure Sym where
  f : Bool
  r : Bool
  deriving DecidableEq

def Sym.fi (g : Sym) (a : Nat) : Nat := if g.f then 7 - a else a
def Sym.ra (g : Sym) (a : Nat) : Nat := if g.r then 7 - a else a

def Sym.sq (g : Sym) (z : Sq) : Sq :=
  ⟨8 * g.ra (z.val / 8) + g.fi (z.val % 8), by
    have := z.isLt; simp only [Sym.ra, Sym.fi]; split <;> split <;> omega⟩

def Sym.col (g : Sym) (c : Color) : Color := if g.r then c.opp else c
def Sym.man (g : Sym) (p : Piece) : Piece := ⟨g.col p.color, p.kind⟩
def Sym.dir (g : Sym) (d : Int × Int) : Int × Int :=
  (if g.f then -d.1 else d.1, if g.r then -d.2 else d.2)
def Sym.brd (g : Sym) (b : Board) : Board := fun z => (b (g.sq z)).map g.man
def Sym.pos (g : Sym) (p : Position) : Position :=
  ⟨g.brd p.board, g.col p.turn, p.castling, p.ep.map g.sq⟩

theorem Sym.sq_sq (g : Sym) (z : Sq) : g.sq (g.sq z) = z := by
  apply Fin.ext
  have := z.isLt
  simp only [Sym.sq, Sym.ra, Sym.fi]
  split <;> split <;> omega

theorem Sym.col_col (g : Sym) (c : Color) : g.col (g.col c) = c := by
  obtain ⟨f, r⟩ := g; cases r <;> cases c <;> rfl

theorem Sym.col_opp (g : Sym) (c : Color) : g.col c.opp = (g.col c).opp := by
  obtain ⟨f, r⟩ := g; cases r <;> cases c <;> rfl

theorem Sym.man_man (g : Sym) (p : Piece) : g.man (g.man p) = p := by
  simp [Sym.man, Sym.col_col]

theorem Sym.dir_dir (g : Sym) (d : Int × Int) : g.dir (g.dir d) = d := by
  obtain ⟨f, r⟩ := g; cases f <;> cases r <;> simp [Sym.dir]

theorem Sym.brd_brd (g : Sym) (b : Board) : g.brd (g.brd b) = b := by
  funext z
  simp only [Sym.brd, Sym.sq_sq, Option.map_map]
  have : g.man ∘ g.man = id := funext g.man_man
  simp [this]

theorem Sym.pos_pos (g : Sym) (p : Position) (h : p.ep = none) : g.pos (g.pos p) = p := by
  cases p; simp only at h; subst h
  simp [Sym.pos, Sym.brd_brd, Sym.col_col]

theorem Sym.file_sq (g : Sym) (z : Sq) : file (g.sq z) = g.fi (file z) := by
  have := z.isLt
  simp only [file, Sym.sq, Sym.ra, Sym.fi]; split <;> split <;> omega

theorem Sym.rank_sq (g : Sym) (z : Sq) : rank (g.sq z) = g.ra (rank z) := by
  have := z.isLt
  simp only [rank, Sym.sq, Sym.ra, Sym.fi]; split <;> split <;> omega

theorem Sym.shift_sq (g : Sym) (x : Sq) (d : Int × Int) :
    shift (g.sq x) (g.dir d) = (shift x d).map g.sq := by
  have hf : file x < 8 := Nat.mod_lt _ (by decide)
  have hr : rank x < 8 := Nat.div_lt_of_lt_mul x.isLt
  simp only [shift, g.file_sq, g.rank_sq]
  generalize file x = a at *
  generalize rank x = b at *
  obtain ⟨u, v⟩ := d
  obtain ⟨f, r⟩ := g
  simp only [mkSq, Sym.dir, Sym.fi, Sym.ra]
  by_cases h : 0 ≤ (a : Int) + u ∧ (a : Int) + u < 8 ∧ 0 ≤ (b : Int) + v ∧ (b : Int) + v < 8
  · rw [dite_eq_left h]
    cases f <;> cases r <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;>
      (rw [dite_eq_left (by omega)]; simp only [Option.map_some, Option.some.injEq]; apply Fin.ext
       simp only [Sym.sq, Sym.fi, Sym.ra, Bool.false_eq_true, ite_true, ite_false]; omega)
  · rw [dite_eq_right h]
    cases f <;> cases r <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;>
      (rw [dite_eq_right (by omega)]; rfl)

theorem Sym.ray_sq (g : Sym) (x : Sq) (d : Int × Int) :
    ray (g.sq x) (g.dir d) = (ray x d).map g.sq := by
  simp only [ray, List.map_filterMap]
  congr 1
  funext k
  rw [← g.shift_sq]
  congr 1
  obtain ⟨f, r⟩ := g
  cases f <;> cases r <;> simp [Sym.dir, Int.mul_neg]

theorem Sym.rook_dir (g : Sym) : ∀ d ∈ rookDirs, g.dir d ∈ rookDirs := by
  obtain ⟨f, r⟩ := g; cases f <;> cases r <;> decide
theorem Sym.bishop_dir (g : Sym) : ∀ d ∈ bishopDirs, g.dir d ∈ bishopDirs := by
  obtain ⟨f, r⟩ := g; cases f <;> cases r <;> decide
theorem Sym.king_dir (g : Sym) : ∀ d ∈ kingDirs, g.dir d ∈ kingDirs := by
  obtain ⟨f, r⟩ := g; cases f <;> cases r <;> decide
theorem Sym.knight_dir (g : Sym) : ∀ d ∈ knightDirs, g.dir d ∈ knightDirs := by
  obtain ⟨f, r⟩ := g; cases f <;> cases r <;> decide

theorem Sym.brd_sq (g : Sym) (b : Board) (z : Sq) : g.brd b (g.sq z) = (b z).map g.man := by
  simp [Sym.brd, g.sq_sq]

theorem Sym.brd_some (g : Sym) {b : Board} {z : Sq} {c : Color} {k : Kind}
    (h : g.brd b z = some ⟨c, k⟩) : b (g.sq z) = some ⟨g.col c, k⟩ := by
  simp only [Sym.brd, Option.map_eq_some_iff] at h
  obtain ⟨p, h1, h2⟩ := h
  rw [h1, ← g.man_man p, h2]; rfl

theorem Sym.first_sq (g : Sym) (b : Board) (l : List Sq) :
    firstMan (g.brd b) (l.map g.sq) = (firstMan b l).map g.man := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    simp only [firstMan, List.map_cons, List.findSome?_cons, g.brd_sq] at ih ⊢
    cases b z with
    | none => simpa using ih
    | some p => rfl

/-- An attack in the image is an attack in the original. -/
theorem Sym.attacked_of (g : Sym) {b : Board} {c : Color} {z : Sq}
    (h : attacked (g.brd b) c z = true) : attacked b (g.col c) (g.sq z) = true := by
  have st : ∀ (ds : List (Int × Int)) (k : Kind) (ds' : List (Int × Int)),
      (∀ d ∈ ds, g.dir d ∈ ds') →
      (ds.any fun d => (shift z d).any fun s => g.brd b s == some ⟨c, k⟩) = true →
      (ds'.any fun d => (shift (g.sq z) d).any fun s => b s == some ⟨g.col c, k⟩) = true := by
    intro ds k ds' hd h
    simp only [List.any_eq_true] at h ⊢
    obtain ⟨d, h1, h2⟩ := h
    refine ⟨g.dir d, hd d h1, ?_⟩
    rw [g.shift_sq]
    cases hs : shift z d with
    | none => rw [hs] at h2; cases h2
    | some s =>
      rw [hs] at h2
      simp only [Option.any_some, beq_iff_eq] at h2
      simp only [Option.map_some, Option.any_some, beq_iff_eq]
      exact g.brd_some h2
  have fm : ∀ (d : Int × Int) (k : Kind), firstMan (g.brd b) (ray z d) = some ⟨c, k⟩ →
      firstMan b (ray (g.sq z) (g.dir d)) = some ⟨g.col c, k⟩ := by
    intro d k h
    have e : ray z d = (ray (g.sq z) (g.dir d)).map g.sq := by
      rw [← g.ray_sq, g.sq_sq, g.dir_dir]
    rw [e, g.first_sq, Option.map_eq_some_iff] at h
    obtain ⟨p, h1, h2⟩ := h
    rw [h1, ← g.man_man p, h2]; rfl
  have sl : ∀ (ds : List (Int × Int)) (k : Kind), (∀ d ∈ ds, g.dir d ∈ ds) →
      (ds.any fun d => firstMan (g.brd b) (ray z d) == some ⟨c, k⟩ ||
        firstMan (g.brd b) (ray z d) == some ⟨c, .queen⟩) = true →
      (ds.any fun d => firstMan b (ray (g.sq z) d) == some ⟨g.col c, k⟩ ||
        firstMan b (ray (g.sq z) d) == some ⟨g.col c, .queen⟩) = true := by
    intro ds k hd h
    simp only [List.any_eq_true, Bool.or_eq_true, beq_iff_eq] at h ⊢
    obtain ⟨d, h1, h2⟩ := h
    exact ⟨g.dir d, hd d h1, h2.imp (fm d k) (fm d .queen)⟩
  have pd : ∀ d ∈ [((1 : Int), -fwd c), (-1, -fwd c)],
      g.dir d ∈ [((1 : Int), -fwd (g.col c)), (-1, -fwd (g.col c))] := by
    obtain ⟨f, r⟩ := g; cases f <;> cases r <;> cases c <;> decide
  simp only [attacked, Bool.or_eq_true] at h ⊢
  rcases h with (((h | h) | h) | h) | h
  · exact .inl (.inl (.inl (.inl (st _ _ _ g.knight_dir h))))
  · exact .inl (.inl (.inl (.inr (st _ _ _ g.king_dir h))))
  · exact .inl (.inl (.inr (st _ _ _ pd h)))
  · exact .inl (.inr (sl _ _ g.rook_dir h))
  · exact .inr (sl _ _ g.bishop_dir h)

theorem Sym.kingSafe_of (g : Sym) {b : Board} {c : Color} (h : kingSafe b c = true) :
    kingSafe (g.brd b) (g.col c) = true := by
  simp only [kingSafe, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, Bool.not_eq_true'] at h ⊢
  intro z _
  by_cases hz : g.brd b z = some ⟨g.col c, .king⟩
  · right
    have h1 := g.brd_some hz
    rw [g.col_col] at h1
    have h2 := (h (g.sq z) (by simp [allSq])).resolve_left (fun h => h h1)
    cases ha : attacked (g.brd b) (g.col c).opp z with
    | false => rfl
    | true =>
      have := g.attacked_of ha
      rw [← g.col_opp, g.col_col, h2] at this; cases this
  · exact .inl hz

theorem Sym.slide_of (g : Sym) {f : Board} {ds : List (Int × Int)} (hd : ∀ d ∈ ds, g.dir d ∈ ds)
    {x y : Sq} (h : slideOk f ds x y = true) : slideOk (g.brd f) ds (g.sq x) (g.sq y) = true := by
  simp only [slideOk, List.any_eq_true, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h ⊢
  obtain ⟨d, h1, h2, h3⟩ := h
  refine ⟨g.dir d, hd d h1, ?_, ?_⟩
  · rw [g.ray_sq, List.contains_iff_mem]
    exact List.mem_map_of_mem (List.contains_iff_mem.mp h2)
  · intro s hs
    rw [g.ray_sq, List.takeWhile_map] at hs
    obtain ⟨s', h4, rfl⟩ := List.mem_map.mp hs
    have e : ((fun z => z != g.sq y) ∘ g.sq) = fun z => z != y := by
      funext z
      rw [Bool.eq_iff_iff]
      simp only [Function.comp, bne_iff_ne, ne_eq]
      constructor
      · intro h e; exact h (by rw [e])
      · intro h e; exact h (by rw [← g.sq_sq z, e, g.sq_sq])
    rw [e] at h4
    rw [g.brd_sq, h3 s' h4]; rfl

theorem Sym.geo_of (g : Sym) {f : Board} {c : Color} {k : Kind} {x y : Sq} {pr : Option Kind}
    (h : geo f c k x y pr = true) : geo (g.brd f) (g.col c) k (g.sq x) (g.sq y) pr = true := by
  cases k with
  | king => cases h
  | pawn =>
    simp only [geo, Bool.and_eq_true, beq_iff_eq] at h ⊢
    have h1 : g.dir (0, fwd c) = (0, fwd (g.col c)) := by
      obtain ⟨f, r⟩ := g; cases f <;> cases r <;> cases c <;> rfl
    have h2 : (rank (g.sq y) = lastRank (g.col c)) ↔ rank y = lastRank c := by
      have hr : rank y < 8 := Nat.div_lt_of_lt_mul y.isLt
      rw [g.rank_sq]
      obtain ⟨f, r⟩ := g
      cases r <;> cases c <;> simp [Sym.ra, Sym.col, lastRank, Color.opp] <;> omega
    rw [← h1, g.shift_sq, h.2]
    refine ⟨?_, rfl⟩
    by_cases h3 : rank y = lastRank c
    · simpa [h3, h2.mpr h3] using h.1
    · simpa [h3, mt h2.mp h3] using h.1
  | knight =>
    simp only [geo, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at h ⊢
    obtain ⟨h0, d, h1, h2⟩ := h
    exact ⟨h0, g.dir d, g.knight_dir d h1, by rw [g.shift_sq, h2]; rfl⟩
  | bishop =>
    simp only [geo, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, g.slide_of g.bishop_dir h.2⟩
  | rook =>
    simp only [geo, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, g.slide_of g.rook_dir h.2⟩
  | queen =>
    simp only [geo, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, g.slide_of g.king_dir h.2⟩

theorem Sym.brd_set (g : Sym) (b : Board) (x : Sq) (v : Option Piece) :
    g.brd (setSq b x v) = setSq (g.brd b) (g.sq x) (v.map g.man) := by
  funext z
  simp only [Sym.brd, setSq]
  by_cases h : g.sq z = x
  · have : z = g.sq x := by rw [← h, g.sq_sq]
    simp [this, g.sq_sq]
  · have : z ≠ g.sq x := by intro e; exact h (by rw [e, g.sq_sq])
    simp [h, this]

/-! ## Positions with four reachable images -/

/-- All four images are reachable. -/
def Rch (p : Position) : Prop := ∀ g : Sym, Reachable (g.pos p)

theorem quiet {B : Board} {f : Board} {c : Color} {k : Kind} {x y : Sq} {pr : Option Kind}
    (hr : Rch ⟨B, c, noC, none⟩) (hx : B x = some ⟨c, k⟩) (hy : B y = none)
    (hf : ∀ s, f s = none → B s = none) (hg : geo f c k x y pr = true)
    (hs : kingSafe (setSq (setSq B x none) y (some ⟨c, pr.getD k⟩)) c = true) :
    Rch ⟨setSq (setSq B x none) y (some ⟨c, pr.getD k⟩), c.opp, noC, none⟩ := by
  intro g
  have e : g.brd (setSq (setSq B x none) y (some ⟨c, pr.getD k⟩)) =
      setSq (setSq (g.brd B) (g.sq x) none) (g.sq y) (some ⟨g.col c, pr.getD k⟩) := by
    rw [g.brd_set, g.brd_set]; rfl
  have h := quiet1 (B := g.brd B) (f := g.brd f) (c := g.col c) (k := k) (x := g.sq x)
    (y := g.sq y) (pr := pr) (hr g) (by rw [g.brd_sq, hx]; rfl) (by rw [g.brd_sq, hy]; rfl)
    (by
      intro s hs
      simp only [Sym.brd, Option.map_eq_none_iff] at hs ⊢
      exact hf _ hs)
    (g.geo_of hg) (by rw [← e]; exact g.kingSafe_of hs)
  rw [← e, ← g.col_opp] at h
  exact h

end Chess.Low
