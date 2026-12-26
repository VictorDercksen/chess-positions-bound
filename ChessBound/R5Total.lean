import ChessBound.R5SymK
import ChessBound.R5Scale
import ChessBound.Invariant
import ChessBound.CheckNear
import ChessBound.KInvariant
/-!
# From the evaluated pairs of kings to the number of plain positions
-/

namespace Chess.R5
open Count

theorem VecOK.eq {n : Nat} {T : Tab} {rr V V' : P Nat n} {F : PS → Nat → Nat} {e e' : Nat} (h : VecOK T rr V F e)
    (hv : V = V') (he : Nat.beq e e' = true) : VecOK T rr V' F e' := by
  rw [← hv, ← Nat.eq_of_beq_eq_true he]; exact h

/-- The value function of one pair, as a number. -/
def PairLE (F R df dr c : Nat) : Prop :=
  S (List.range 8) (fun s => VF (Hv hh) (fileAt F R df dr) 8 ⟨0, 0, 0, 0⟩ s) ≤ c * Ew F R df dr

theorem PairLE.of {T : Tab} {rr V : P Nat 0} {F R df dr e v c : Nat}
    (h : VecOK T rr V (VF (Hv hX) (fileAt F R df dr) 8) e) (hT : Nat.beq (look T ⟨0, 0, 0, 0⟩) 1 = true)
    (hv : Nat.beq (dsum V) v = true) (hc : Nat.ble (e * v) (2 ^ 24 * (c * Ew F R df dr)) = true) : PairLE F R df dr c := by
  have hI : Ix T ⟨0, 0, 0, 0⟩ 0 := ⟨by decide, by decide, by decide, by decide, Nat.eq_of_beq_eq_true hT⟩
  have h1 := Nat.le_trans (h.fin hI hv) (Nat.le_of_ble_eq_true hc)
  rw [VF_hX] at h1
  exact Nat.le_of_mul_le_mul_left h1 (Nat.two_pow_pos 24)

/-- The step from the value function to the number of positions of one pair. This is what the table of constants must
give. It is a hypothesis here. (`pair_card` proves it from `TableOK hh Sc`, but that statement is false: it includes
`f > min a b`, where `hh` is 0. So `pair_card` can not be used; a version with the conditions of the geometry is needed.) -/
def PairCard : Prop := ∀ F R df dr c, PairLE F R df dr c → CardLE (Pos F R df dr) (c / Sc)

/-- Kings beside each other. -/
def adjK (F R df dr : Nat) : Bool := Nat.ble (absd F df) 1 && Nat.ble (absd R dr) 1

theorem not_adj {b : Board} (h : Nrm b) {F R df dr : Nat} (hk : Kg b F R df dr) : adjK F R df dr = false := by
  apply Classical.byContradiction; intro h1
  have h1 : adjK F R df dr = true := by simpa using h1
  simp only [adjK, Bool.and_eq_true] at h1
  have a := Nat.le_of_ble_eq_true h1.1
  have b' := Nat.le_of_ble_eq_true h1.2
  have hne : ¬(df = F ∧ dr = R) := by
    rintro ⟨rfl, rfl⟩; have := hk.wk; rw [hk.bk] at this; cases this
  have hs : shift (qs F R) ((df : Int) - F, (dr : Int) - R) = some (qs df dr) :=
    shift_qs hk.hF hk.hR hk.hdf hk.hdr (by simp only; omega) (by simp only; omega)
  have hd : ((df : Int) - F, (dr : Int) - R) ∈ kingDirs := by
    unfold absd at a b'
    have h1 : (df : Int) - F = 0 ∨ (df : Int) - F = 1 ∨ (df : Int) - F = -1 := by omega
    have h2 : (dr : Int) - R = 0 ∨ (dr : Int) - R = 1 ∨ (dr : Int) - R = -1 := by omega
    have h3 : (df : Int) - F ≠ 0 ∨ (dr : Int) - R ≠ 0 := by omega
    rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> rw [h1, h2] at h3 ⊢ <;>
      first | decide | (exfalso; omega)
  have := attacked_of (b := b) (c := .black) hk.bk (.inr (.inl ⟨rfl, _, hd, hs⟩))
  rw [not_attacked h.safe hk.wk] at this; cases this

/-- Bounds for all squares of `D`'s king on files a to d: entry `8 df + dr`. -/
def SqLE (F R : Nat) (cs : List Nat) : Prop :=
  ∀ df < 4, ∀ dr < 8, adjK F R df dr = true ∨ PairLE F R df dr (cs.getD (8 * df + dr) 0)

/-- One entry of `SqLE`. -/
def SqE (F R : Nat) (cs : List Nat) (df dr : Nat) : Prop :=
  adjK F R df dr = true ∨ PairLE F R df dr (cs.getD (8 * df + dr) 0)

theorem SqLE.of {F R : Nat} {cs : List Nat}
    (h0 : SqE F R cs 0 0) (h1 : SqE F R cs 0 1) (h2 : SqE F R cs 0 2) (h3 : SqE F R cs 0 3)
    (h4 : SqE F R cs 0 4) (h5 : SqE F R cs 0 5) (h6 : SqE F R cs 0 6) (h7 : SqE F R cs 0 7)
    (h8 : SqE F R cs 1 0) (h9 : SqE F R cs 1 1) (h10 : SqE F R cs 1 2) (h11 : SqE F R cs 1 3)
    (h12 : SqE F R cs 1 4) (h13 : SqE F R cs 1 5) (h14 : SqE F R cs 1 6) (h15 : SqE F R cs 1 7)
    (h16 : SqE F R cs 2 0) (h17 : SqE F R cs 2 1) (h18 : SqE F R cs 2 2) (h19 : SqE F R cs 2 3)
    (h20 : SqE F R cs 2 4) (h21 : SqE F R cs 2 5) (h22 : SqE F R cs 2 6) (h23 : SqE F R cs 2 7)
    (h24 : SqE F R cs 3 0) (h25 : SqE F R cs 3 1) (h26 : SqE F R cs 3 2) (h27 : SqE F R cs 3 3)
    (h28 : SqE F R cs 3 4) (h29 : SqE F R cs 3 5) (h30 : SqE F R cs 3 6) (h31 : SqE F R cs 3 7) : SqLE F R cs := by
  intro df hdf dr hdr
  show SqE F R cs df dr
  rcases (by omega : df = 0 ∨ df = 1 ∨ df = 2 ∨ df = 3) with rfl | rfl | rfl | rfl <;>
  rcases (by omega : dr = 0 ∨ dr = 1 ∨ dr = 2 ∨ dr = 3 ∨ dr = 4 ∨ dr = 5 ∨ dr = 6 ∨ dr = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

/-- Boards with a bad shape. -/
def BadB (b : Board) : Prop :=
  Half b ∧ ∃ F R df dr, df < 4 ∧ Kg b F R df dr ∧ good (ofl (ub b) F R df dr) = false

theorem square_card (hT : PairCard) {F R : Nat} {cs : List Nat} (h : SqLE F R cs) :
    CardLE (fun b => ∃ df < 4, ∃ dr < 8, Pos F R df dr b)
      (S (List.range 4) fun df => S (List.range 8) fun dr => cs.getD (8 * df + dr) 0 / Sc) := by
  refine (CardLE.exists_mem (List.range 4) _ (P := fun df b => ∃ dr ∈ List.range 8, Pos F R df dr b) fun df hdf =>
    CardLE.exists_mem (List.range 8) _ (P := fun dr b => Pos F R df dr b) fun dr hdr => ?_).mono ?_ (Nat.le_refl _)
  · rcases h df (List.mem_range.1 hdf) dr (List.mem_range.1 hdr) with h1 | h1
    · refine (CardLE.false fun b hb => ?_).mono (fun _ h => h) (Nat.zero_le _)
      rw [not_adj hb.1 hb.2.1] at h1; cases h1
    · exact hT F R df dr _ h1
  · rintro b ⟨df, hdf, dr, hdr, hb⟩
    exact ⟨df, List.mem_range.2 hdf, dr, List.mem_range.2 hdr, hb⟩

/-- Total for the bounds `cs R F`. -/
def total (cs : Nat → Nat → List Nat) : Nat :=
  S (List.range 8) fun F => S (List.range 8) fun R => S (List.range 4) fun df => S (List.range 8) fun dr =>
    (cs F R).getD (8 * df + dr) 0 / Sc

theorem half_card (hT : PairCard) {cs : Nat → Nat → List Nat} (h : ∀ F < 8, ∀ R < 8, SqLE F R (cs F R))
    {Nb : Nat} (hb : CardLE BadB Nb) : CardLE Half (total cs + Nb) := by
  have h1 : CardLE (fun b => ∃ F ∈ List.range 8, ∃ R ∈ List.range 8, ∃ df < 4, ∃ dr < 8, Pos F R df dr b) (total cs) :=
    CardLE.exists_mem (List.range 8) _ fun F hF => CardLE.exists_mem (List.range 8) _ fun R hR =>
      square_card hT (h F (List.mem_range.1 hF) R (List.mem_range.1 hR))
  refine (h1.or hb).mono (fun b hbd => ?_) (Nat.le_refl _)
  obtain ⟨hn, df, hdf, dr, hdr, hk⟩ := hbd
  obtain ⟨F, hF, R, hR, hw⟩ := king_at hn.inv.whiteKing
  have kg : Kg b F R df dr := ⟨hF, hR, by omega, hdr, hw, hk⟩
  by_cases hg : good (ofl (ub b) F R df dr) = true
  · exact .inl ⟨F, List.mem_range.2 hF, R, List.mem_range.2 hR, df, hdf, dr, hdr, hn, kg, hg⟩
  · exact .inr ⟨⟨hn, df, hdf, dr, hdr, hk⟩, F, R, df, dr, hdf, kg, by simpa using hg⟩

/-- Positions without castling right and en passant target. -/
def Plain (p : Position) : Prop := p.castling = ⟨false, false, false, false⟩ ∧ p.ep = none

/-- The number of reachable plain positions, from the evaluated squares, `PairCard` and the bad shapes. -/
theorem plain_card (hT : PairCard) {cs : Nat → Nat → List Nat} (h : ∀ F < 8, ∀ R < 8, SqLE F R (cs F R))
    {Nb : Nat} (hb : CardLE BadB Nb) :
    CardLE (fun p => Plain p ∧ Inv p ∧ NearCheck p ∧ KInv p) (4 * (total cs + Nb)) := by
  have side : ∀ t : Color, CardLE (fun p => p.turn = t ∧ Plain p ∧ Inv p ∧ NearCheck p ∧ KInv p)
      (2 * (total cs + Nb)) := by
    intro t
    obtain ⟨f, h1, h2⟩ := half_total (half_card hT h hb) t.opp
    have hg : ∀ p : Position, (p.turn = t ∧ Plain p ∧ Inv p ∧ NearCheck p ∧ KInv p) → GB t.opp p.board := by
      rintro ⟨b, tu, r, e⟩ ⟨ht, ⟨hr, he⟩, hi, hn, hk⟩
      simp only at ht hr he; subst ht hr he
      refine ⟨hi.board, hi.safe, ?_, hk⟩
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

/-- The number of reachable positions, from the evaluated squares, `PairCard`, the bad shapes and the positions with a
castling right or an en passant target. -/
theorem reachable_card_of (hT : PairCard) {cs : Nat → Nat → List Nat} (h : ∀ F < 8, ∀ R < 8, SqLE F R (cs F R))
    {Nb Ns N : Nat} (hb : CardLE BadB Nb)
    (hs : CardLE (fun p => Inv p ∧ (p.castling ≠ ⟨false, false, false, false⟩ ∨ p.ep ≠ none)) Ns)
    (hN : 4 * (total cs + Nb) + Ns ≤ N) : ∃ f : {p : Position // Reachable p} → Fin N, Function.Injective f := by
  refine CardLE.fin (((plain_card hT h hb).or hs).mono (fun p hp => ?_) hN)
  by_cases h1 : Plain p
  · exact .inl ⟨h1, reachable_inv hp, reachable_near hp, reachable_kinv hp⟩
  · refine .inr ⟨reachable_inv hp, ?_⟩
    unfold Plain at h1
    by_cases h2 : p.castling = ⟨false, false, false, false⟩
    · exact .inr fun h3 => h1 ⟨h2, h3⟩
    · exact .inl h2

end Chess.R5
