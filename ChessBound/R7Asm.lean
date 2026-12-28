import ChessBound.R7Pairs
import ChessBound.R7Castle
/-!
# Lemmas for the assembly of the generated theorems
-/

namespace Chess.R7
open Count R5 R6

theorem lt_zero {P : Nat → Prop} : ∀ i < 0, P i := fun _ h => absurd h (Nat.not_lt_zero _)
theorem lt_snoc {P : Nat → Prop} {n : Nat} (h : ∀ i < n, P i) (hn : P n) : ∀ i < n + 1, P i := fun i hi =>
  if e : i = n then e ▸ hn else h i (by omega)

/-- What is proved for a square of `D`'s king, entry `i = 8 df + dr`. -/
def Pa (DK F R : Nat) (cs : List Nat) (i : Nat) : Prop := adjK F R (i / 8) (i % 8) = true ∨ PairN DK F R (i / 8) (i % 8) (cs.getD i 0)

theorem SqN.of {DK F R : Nat} {cs : List Nat} (h : ∀ i < 32, Pa DK F R cs i) : SqN DK F R cs := fun df h1 dr h2 => by
  have := h (8 * df + dr) (by omega)
  unfold Pa at this
  rwa [show (8 * df + dr) / 8 = df by omega, show (8 * df + dr) % 8 = dr by omega] at this

/-- All squares of `M`'s king, entry `8 F + R`. -/
theorem sq_all {DK : Nat} {L : List (List Nat)} (h : ∀ i < 64, SqN DK (i / 8) (i % 8) (L.getD i [])) : ∀ F < 8, ∀ R < 8, SqN DK F R (L.getD (8 * F + R) []) :=
  fun F h1 R h2 => by
    have := h (8 * F + R) (by omega)
    rwa [show (8 * F + R) / 8 = F by omega, show (8 * F + R) % 8 = R by omega] at this

/-! ## Castling -/

/-- Number of a pair of rights. -/
def riC (x : Ri) : Nat := (if x.1 then 1 else 0) + if x.2 then 2 else 0
/-- Values from a table: entry `4 i + j` for the rights, then the squares of the kings that are not at home. -/
def cvL (L : List (List Nat)) : CV := fun x y F R df dr =>
  (L.getD (4 * riC x + riC y) []).getD ((if x = no2 then 8 * F + R else 0) + if y = no2 then 8 * df + dr else 0) 0

def CaP (v : CV) (x y : Ri) : Prop := ∀ p ∈ kS x 0, ∀ q ∈ kS y 7,
  adjK p.1 p.2 q.1 q.2 = true ∨ CardLE (PosR (rS x 0) (rS y 7) p.1 p.2 q.1 q.2) (v x y p.1 p.2 q.1 q.2)

theorem CasOK.of {v : CV} (h : ∀ x ∈ all2, ∀ y ∈ all2, (x ≠ no2 ∨ y ≠ no2) → CaP v x y) : CasOK v :=
  fun x y hxy => h x (mem_all2 x) y (mem_all2 y) hxy

theorem no_no {x : Ri} (h : no2 = x) : ¬ (x ≠ no2 ∨ x ≠ no2) := fun h1 => h1.elim (fun h2 => h2 h.symm) fun h2 => h2 h.symm

theorem all_nil {α : Type} {P : α → Prop} : ∀ x ∈ ([] : List α), P x := fun _ h => by cases h
theorem all_cons {α : Type} {P : α → Prop} {a : α} {l : List α} (h : P a) (hl : ∀ x ∈ l, P x) : ∀ x ∈ a :: l, P x := fun x hx => by
  cases hx with
  | head => exact h
  | tail _ hx => exact hl x hx

/-- A king can not stand on the square of a rook. -/
theorem posR_none {mw mb : List (Nat × Nat)} {F R df dr v : Nat} (h : (decide ((F, R) ∈ mw ++ mb) || decide ((df, dr) ∈ mw ++ mb)) = true) :
    CardLE (PosR mw mb F R df dr) v := by
  refine (CardLE.false fun b hb => ?_).mono (fun _ h => h) (Nat.zero_le _)
  obtain ⟨_, hk, hr⟩ := hb
  have key : ∀ f r c, (f, r) ∈ mw ++ mb → b (qs f r) = some ⟨c, .king⟩ → False := by
    intro f r c hm h1
    rcases List.mem_append.1 hm with h2 | h2
    · have := (hr.w _ h2).2.2; rw [h1] at this; cases this
    · have := (hr.b _ h2).2.2; rw [h1] at this; cases this
  rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
  exact h.elim (fun h => key _ _ _ h hk.wk) fun h => key _ _ _ h hk.bk

/-- The final count from tables of values, with the distance 4. -/
theorem final7 {L C : List (List Nat)} {N : Nat} (h : ∀ i < 64, SqN 4 (i / 8) (i % 8) (L.getD i [])) (hc : CasOK (cvL C))
    (hN : Nat.ble (4 * total7 (fun F R => L.getD (8 * F + R) []) + (2 * castN (cvL C) + epN7)) N = true) :
    ∃ f : {p : Position // Reachable p} → Fin N, Function.Injective f :=
  reachable_card7C (sq_all h) hc (Nat.le_of_ble_eq_true hN)

end Chess.R7
