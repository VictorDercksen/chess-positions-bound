import ChessBound.R5SymK
import ChessBound.R5Eval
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
    (h : VecOK T rr V (VF (Hv hh) (fileAt F R df dr) 8) e) (hT : Nat.beq (look T ⟨0, 0, 0, 0⟩) 1 = true)
    (hv : Nat.beq (dsum V) v = true) (hc : Nat.ble (e * v) (c * Ew F R df dr) = true) : PairLE F R df dr c := by
  have hI : Ix T ⟨0, 0, 0, 0⟩ 0 := ⟨by decide, by decide, by decide, by decide, Nat.eq_of_beq_eq_true hT⟩
  exact Nat.le_trans (h.fin hI hv) (Nat.le_of_ble_eq_true hc)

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

/-- Boards with a bad shape. -/
def BadB (b : Board) : Prop :=
  Half b ∧ ∃ F R df dr, df < 4 ∧ Kg b F R df dr ∧ good (ofl (ub b) F R df dr) = false

theorem square_card (hT : TableOK hh Sc) {F R : Nat} {cs : List Nat} (h : SqLE F R cs) :
    CardLE (fun b => ∃ df < 4, ∃ dr < 8, Pos F R df dr b)
      (S (List.range 4) fun df => S (List.range 8) fun dr => cs.getD (8 * df + dr) 0 / Sc) := by
  refine (CardLE.exists_mem (List.range 4) _ (P := fun df b => ∃ dr ∈ List.range 8, Pos F R df dr b) fun df hdf =>
    CardLE.exists_mem (List.range 8) _ (P := fun dr b => Pos F R df dr b) fun dr hdr => ?_).mono ?_ (Nat.le_refl _)
  · rcases h df (List.mem_range.1 hdf) dr (List.mem_range.1 hdr) with h1 | h1
    · refine (CardLE.false fun b hb => ?_).mono (fun _ h => h) (Nat.zero_le _)
      rw [not_adj hb.1 hb.2.1] at h1; cases h1
    · exact pair_card (Nat.two_pow_pos 88) hT h1
  · rintro b ⟨df, hdf, dr, hdr, hb⟩
    exact ⟨df, List.mem_range.2 hdf, dr, List.mem_range.2 hdr, hb⟩

/-- Total for the bounds `cs R F`. -/
def total (cs : Nat → Nat → List Nat) : Nat :=
  S (List.range 8) fun F => S (List.range 8) fun R => S (List.range 4) fun df => S (List.range 8) fun dr =>
    (cs F R).getD (8 * df + dr) 0 / Sc

theorem half_card (hT : TableOK hh Sc) {cs : Nat → Nat → List Nat} (h : ∀ F < 8, ∀ R < 8, SqLE F R (cs F R))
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

/-- The number of reachable plain positions, from the evaluated squares, the table and the bad shapes. -/
theorem plain_card (hT : TableOK hh Sc) {cs : Nat → Nat → List Nat} (h : ∀ F < 8, ∀ R < 8, SqLE F R (cs F R))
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

end Chess.R5
