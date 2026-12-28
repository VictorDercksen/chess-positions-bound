import ChessBound.R7Card3
import ChessBound.R5Total
/-!
# From the pairs of kings to the reachable positions
-/

namespace Chess.R7
open Count R5 DC

/-- Bound for one pair of kings. -/
def PairN (DK F R df dr c : Nat) : Prop := CardLE (fun b => Nrm b ∧ Kg b F R df dr ∧ Rul DK .white b) c

theorem PairN.of {DK F R df dr c1 c2 c : Nat} (h1 : CardLE (PosS DK F R df dr) c1) (h2 : CardLE (PosP DK F R df dr) c2) (hc : c1 + c2 ≤ c) :
    PairN DK F R df dr c :=
  (h1.or h2).mono (fun _ hb => hb.2.2.elim (fun h => .inl ⟨hb.1, hb.2.1, h⟩) fun h => .inr ⟨hb.1, hb.2.1, h⟩) hc

/-- Bounds for all squares of `D`'s king on files a to d: entry `8 df + dr`. -/
def SqN (DK F R : Nat) (cs : List Nat) : Prop := ∀ df < 4, ∀ dr < 8, adjK F R df dr = true ∨ PairN DK F R df dr (cs.getD (8 * df + dr) 0)

theorem square_card7 {DK F R : Nat} {cs : List Nat} (h : SqN DK F R cs) :
    CardLE (fun b => ∃ df < 4, ∃ dr < 8, Nrm b ∧ Kg b F R df dr ∧ Rul DK .white b)
      (S (List.range 4) fun df => S (List.range 8) fun dr => cs.getD (8 * df + dr) 0) := by
  refine (CardLE.exists_mem (List.range 4) _ (P := fun df b => ∃ dr ∈ List.range 8, Nrm b ∧ Kg b F R df dr ∧ Rul DK .white b) fun df hdf =>
    CardLE.exists_mem (List.range 8) _ (P := fun dr b => Nrm b ∧ Kg b F R df dr ∧ Rul DK .white b) fun dr hdr => ?_).mono ?_ (Nat.le_refl _)
  · rcases h df (List.mem_range.1 hdf) dr (List.mem_range.1 hdr) with h1 | h1
    · refine (CardLE.false fun b hb => ?_).mono (fun _ h => h) (Nat.zero_le _)
      rw [not_adj hb.1 hb.2.1] at h1; cases h1
    · exact h1
  · rintro b ⟨df, hdf, dr, hdr, hb⟩
    exact ⟨df, List.mem_range.2 hdf, dr, List.mem_range.2 hdr, hb⟩

def total7 (cs : Nat → Nat → List Nat) : Nat :=
  S (List.range 8) fun F => S (List.range 8) fun R => S (List.range 4) fun df => S (List.range 8) fun dr => (cs F R).getD (8 * df + dr) 0

theorem half_card7 {DK : Nat} {cs : Nat → Nat → List Nat} (h : ∀ F < 8, ∀ R < 8, SqN DK F R (cs F R)) : CardLE (Half7 DK) (total7 cs) := by
  have h1 : CardLE (fun b => ∃ F ∈ List.range 8, ∃ R ∈ List.range 8, ∃ df < 4, ∃ dr < 8, Nrm b ∧ Kg b F R df dr ∧ Rul DK .white b) (total7 cs) :=
    CardLE.exists_mem (List.range 8) _ fun F hF => CardLE.exists_mem (List.range 8) _ fun R hR =>
      square_card7 (h F (List.mem_range.1 hF) R (List.mem_range.1 hR))
  refine h1.mono (fun b hbd => ?_) (Nat.le_refl _)
  obtain ⟨⟨hn, df, hdf, dr, hdr, hk⟩, hr⟩ := hbd
  obtain ⟨F, hF, R, hR, hw⟩ := king_at hn.inv.whiteKing
  exact ⟨F, List.mem_range.2 hF, R, List.mem_range.2 hR, df, hdf, dr, hdr, hn, ⟨hF, hR, by omega, hdr, hw, hk⟩, hr⟩

theorem plain_card7 {DK : Nat} {cs : Nat → Nat → List Nat} (h : ∀ F < 8, ∀ R < 8, SqN DK F R (cs F R)) :
    CardLE (fun p => Plain p ∧ Inv p ∧ NearCheck p ∧ KInv p ∧ (S1 DK p ∨ S2 DK p)) (4 * total7 cs) := by
  have side : ∀ t : Color, CardLE (fun p => p.turn = t ∧ Plain p ∧ Inv p ∧ NearCheck p ∧ KInv p ∧ (S1 DK p ∨ S2 DK p)) (2 * total7 cs) := by
    intro t
    obtain ⟨f, h1, h2⟩ := half_total7 (half_card7 h) t.opp
    have hg : ∀ p : Position, (p.turn = t ∧ Plain p ∧ Inv p ∧ NearCheck p ∧ KInv p ∧ (S1 DK p ∨ S2 DK p)) → GB t.opp p.board ∧ Rul DK t.opp p.board := by
      rintro ⟨b, tu, r, e⟩ ⟨ht, ⟨hr, he⟩, hi, hn, hk, hs⟩
      have hru := rul_of hs
      simp only at ht hr he; subst ht hr he
      refine ⟨⟨hi.board, hi.safe, ?_, hk⟩, hru⟩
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

/-- The number of reachable positions, from the bounds for the pairs of kings and for the positions with a castling right or an en passant
target. -/
theorem reachable_card7 {DK : Nat} {cs : Nat → Nat → List Nat} (h : ∀ F < 8, ∀ R < 8, SqN DK F R (cs F R)) {Ns N : Nat}
    (hs : CardLE (fun p => Inv p ∧ (p.castling ≠ ⟨false, false, false, false⟩ ∨ p.ep ≠ none)) Ns)
    (hN : 4 * total7 cs + Ns ≤ N) : ∃ f : {p : Position // Reachable p} → Fin N, Function.Injective f := by
  refine CardLE.fin (((plain_card7 h).or hs).mono (fun p hp => ?_) hN)
  by_cases h1 : Plain p
  · exact .inl ⟨h1, reachable_inv hp, reachable_near hp, reachable_kinv hp, reachable_S1_or_S2 DK hp⟩
  · refine .inr ⟨reachable_inv hp, ?_⟩
    unfold Plain at h1
    by_cases h2 : p.castling = ⟨false, false, false, false⟩
    · exact .inr fun h3 => h1 ⟨h2, h3⟩
    · exact .inl h2

end Chess.R7
