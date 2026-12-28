import ChessBound.R7Total
import ChessBound.R7Link
import ChessBound.R7CardC
import ChessBound.R6IfaceE
/-!
# Forms of the final statements for the generated modules
-/

namespace Chess.R7
open Count R5 R6

/-- Factors: group of `M`'s king, type of `D`'s king, number of officers. -/
def facL (L : List (List (List Nat))) (g td n : Nat) : Nat := ((L.getD g []).getD td []).getD n 0

theorem facL_big {L : List (List (List Nat))} (h : (L.all fun x => x.all fun y => Nat.ble y.length 28) = true) (g td : Nat) :
    ∀ n, 28 ≤ n → facL L g td n = 0 := by
  intro n hn
  have h1 : ∀ x ∈ L, ∀ y ∈ x, y.length ≤ 28 := fun x hx y hy =>
    Nat.le_of_ble_eq_true (List.all_eq_true.1 (List.all_eq_true.1 h x hx) y hy)
  unfold facL
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none]; · rfl
  refine Nat.le_trans ?_ hn
  rw [List.getD_eq_getElem?_getD]
  cases h2 : (L.getD g [])[td]? with
  | none => exact Nat.zero_le _
  | some y =>
    refine h1 (L.getD g []) ?_ y (List.mem_of_getElem? h2)
    rw [List.getD_eq_getElem?_getD] at h2 ⊢
    cases h3 : L[g]? with
    | none => rw [h3] at h2; cases h2
    | some x => exact List.mem_of_getElem? h3

theorem topOK.of {L : List (List (List Nat))} (hL : (L.all fun x => x.all fun y => Nat.ble y.length 28) = true) {g td : Nat} {sg : Nat → Nat}
    {w lam n N : Nat} {V : P Nat n} {T : P (P Nat 5) n} (hN : Nat.beq N (2 ^ n) = true)
    (h : ∀ t < N, ((List.range 28).all fun i => Nat.ble (facL L g td i * (sg i * dig w (V.get t) i)) (2 ^ lam * (T.get t).get i)) = true) :
    topOK (facL L g td) sg w lam V T := ⟨facL_big hL g td, by rw [← Nat.eq_of_beq_eq_true hN]; exact h⟩

/-! ## Tables

What the runs use of the table side: factors `L` (group of `M`'s king, type of `D`'s king, number of officers) and constants `c` for the types `lo ≤ td < hi`
of the square of `D`'s king. -/

def Tab1 (lo hi : Nat) (L : List (List (List Nat))) (c : Nat → Nat → Nat → Nat → Nat) : Prop :=
  ∀ tm < 6, ∀ td, lo ≤ td → td < hi → TabS1E tm td fun n a b f => facL L (grp6 tm) td n * c n a b f
def Tab2 (lo hi : Nat) (L : List (List (List Nat))) (c : Nat → Nat → Nat → Nat → Nat) : Prop :=
  ∀ tm < 6, ∀ td, lo ≤ td → td < hi → TabS2 tm td fun n a b f => facL L (grp6 tm) td n * c n a b f

theorem Tab1.at {lo hi : Nat} {L : List (List (List Nat))} {c : Nat → Nat → Nat → Nat → Nat} (h : Tab1 lo hi L c) {tm td : Nat}
    (hs : (Nat.blt tm 6 && Nat.ble lo td && Nat.blt td hi) = true) : TabS1E tm td fun n a b f => facL L (grp6 tm) td n * c n a b f := by
  simp only [Bool.and_eq_true] at hs
  exact h tm (Nat.le_of_ble_eq_true hs.1.1) td (Nat.le_of_ble_eq_true hs.1.2) (Nat.le_of_ble_eq_true hs.2)
theorem Tab2.at {lo hi : Nat} {L : List (List (List Nat))} {c : Nat → Nat → Nat → Nat → Nat} (h : Tab2 lo hi L c) {tm td : Nat}
    (hs : (Nat.blt tm 6 && Nat.ble lo td && Nat.blt td hi) = true) : TabS2 tm td fun n a b f => facL L (grp6 tm) td n * c n a b f := by
  simp only [Bool.and_eq_true] at hs
  exact h tm (Nat.le_of_ble_eq_true hs.1.1) td (Nat.le_of_ble_eq_true hs.1.2) (Nat.le_of_ble_eq_true hs.2)

/-- Castling: `L` at the numbers of the rooks of `M` and `D` on given squares. -/
def Tab3 (lo hi : Nat) (L : List (List (List Nat))) (c : Nat → Nat → Nat → Nat → Nat) : Prop :=
  ∀ tm < 6, ∀ td, lo ≤ td → td < hi → ∀ nw < 3, ∀ nb < 3, 0 < nw + nb → TabR tm td nw nb fun n a b f => facL L nw nb n * c n a b f

theorem Tab3.at {lo hi : Nat} {L : List (List (List Nat))} {c : Nat → Nat → Nat → Nat → Nat} (h : Tab3 lo hi L c) {tm td nw nb : Nat}
    (hs : (Nat.blt tm 6 && Nat.ble lo td && Nat.blt td hi && Nat.blt nw 3 && Nat.blt nb 3 && Nat.blt 0 (nw + nb)) = true) :
    TabR tm td nw nb fun n a b f => facL L nw nb n * c n a b f := by
  simp only [Bool.and_eq_true] at hs
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hs
  exact h tm (Nat.le_of_ble_eq_true h1) td (Nat.le_of_ble_eq_true h2) (Nat.le_of_ble_eq_true h3) nw (Nat.le_of_ble_eq_true h4) nb
    (Nat.le_of_ble_eq_true h5) (Nat.le_of_ble_eq_true h6)

theorem S3_pair {mw mb : List (Nat × Nat)} {F R df dr e z : Nat} {c : Nat → Nat → Nat → Nat → Nat} {K : Nat} {φ : Nat → Nat} {X Y v : Nat}
    (hT : TabR (ktyp F R) (ktyp df dr) mw.length mb.length fun n a b f => φ n * c n a b f)
    (hX : S (List.range 8) (fun s => VF7 (Hv (hF φ c K)) (fileR (mw ++ mb) F R df dr) 8 ⟨0, 0, 0, 0⟩ 0 s) ≤ X)
    (hY : S (List.range 8) (fun s => VF7 (Hv (hF φ c K)) (fileRB (mw ++ mb) F R df dr e z) 8 ⟨0, 0, 0, 0⟩ 0 s) ≤ Y)
    (hs : (decide (mw ++ mb).Nodup && Nat.ble 2 z && Nat.ble 1 e) = true)
    (hv : Nat.ble (16 * z * EwB F R df dr e * X + 6 * EwP F R df dr * Y) (v * (16 * 2 ^ 20 * 2 ^ K * z * EwP F R df dr * EwB F R df dr e)) = true) :
    CardLE (PosR mw mb F R df dr) v := by
  simp only [Bool.and_eq_true] at hs
  obtain ⟨⟨h1, h2⟩, h3⟩ := hs
  exact (pairR (of_decide_eq_true h1) hT (hF_ok φ c K) (Nat.le_of_ble_eq_true h2) (Nat.le_of_ble_eq_true h3) (Nat.two_pow_pos K) hX hY).mono
    (fun _ h => h) (div_ble hv)

theorem TableS1E.tab (h : TableS1E) : Tab1 0 3 fXE c6E := fun tm htm td _ htd => h tm htm td htd
theorem TableS2E.tab (h : TableS2E) : Tab2 0 3 mXE c6E := fun tm htm td _ htd => h tm htm td htd

/-- Both parts of a pair. -/
theorem pairN_mk {DK F R df dr c1 c2 c : Nat} (h1 : CardLE (PosS DK F R df dr) c1) (h2 : CardLE (PosP DK F R df dr) c2)
    (hc : Nat.ble (c1 + c2) c = true) : PairN DK F R df dr c := PairN.of h1 h2 (Nat.le_of_ble_eq_true hc)

end Chess.R7
