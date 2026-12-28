import ChessBound.R7Total
import ChessBound.R7Link
import ChessBound.R7CardC
import ChessBound.R7CardN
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

/-- The surplus of the factors. -/
def surL (L LB : List (List (List Nat))) (g td n : Nat) : Nat := facL LB g td n - facL L g td n

/-- `M` are the products of the factors and the units of the certificate, `N ≤ 2 ^ n` the number of entries that are not filled up. -/
theorem topOK.of {φ sg : Nat → Nat} (hφ : ∀ i, 28 ≤ i → φ i = 0) (M : List Nat) (hM : ((List.range 28).all fun i => Nat.beq (φ i * sg i) (M.getD i 0)) = true)
    {w lam n N : Nat} {V : P Nat n} {T : P (P Nat 5) n} (hN : Nat.beq N (2 ^ n) = true)
    (h : ∀ t < N, ((List.range 28).all fun i => Nat.ble (M.getD i 0 * dig w (V.get t) i) (2 ^ lam * (T.get t).get i)) = true) :
    topOK φ sg w lam V T := ⟨hφ, by
  rw [← Nat.eq_of_beq_eq_true hN]
  intro t ht
  rw [List.all_eq_true]; intro i hi
  have h1 := List.all_eq_true.1 (h t ht) i hi
  have h2 := Nat.eq_of_beq_eq_true (List.all_eq_true.1 hM i hi)
  rw [← h2, Nat.mul_assoc] at h1
  exact h1⟩

theorem surL_big {L LB : List (List (List Nat))} (h : (LB.all fun x => x.all fun y => Nat.ble y.length 28) = true) (g td : Nat) :
    ∀ n, 28 ≤ n → surL L LB g td n = 0 := fun n hn => by unfold surL; rw [facL_big h g td n hn, Nat.zero_sub]

/-! ## Tables

What the runs use of the table side: factors `L` (group of `M`'s king, type of `D`'s king, number of officers) and constants `c` for the types `lo ≤ td < hi`
of the square of `D`'s king. -/

def Tab1 (lo hi : Nat) (L LB : List (List (List Nat))) (c : Nat → Nat → Nat → Nat → Nat) : Prop :=
  ∀ tm < 6, ∀ td, lo ≤ td → td < hi → TabN1 tm td (facL L (grp6 tm) td) (facL LB (grp6 tm) td) c
def Tab2 (lo hi : Nat) (L LB : List (List (List Nat))) (c : Nat → Nat → Nat → Nat → Nat) : Prop :=
  ∀ tm < 6, ∀ td, lo ≤ td → td < hi → TabN2 tm td (facL L (grp6 tm) td) (facL LB (grp6 tm) td) c

theorem Tab1.at {lo hi : Nat} {L LB : List (List (List Nat))} {c : Nat → Nat → Nat → Nat → Nat} (h : Tab1 lo hi L LB c) {tm td : Nat}
    (hs : (Nat.blt tm 6 && Nat.ble lo td && Nat.blt td hi) = true) : TabN1 tm td (facL L (grp6 tm) td) (facL LB (grp6 tm) td) c := by
  simp only [Bool.and_eq_true] at hs
  exact h tm (Nat.le_of_ble_eq_true hs.1.1) td (Nat.le_of_ble_eq_true hs.1.2) (Nat.le_of_ble_eq_true hs.2)
theorem Tab2.at {lo hi : Nat} {L LB : List (List (List Nat))} {c : Nat → Nat → Nat → Nat → Nat} (h : Tab2 lo hi L LB c) {tm td : Nat}
    (hs : (Nat.blt tm 6 && Nat.ble lo td && Nat.blt td hi) = true) : TabN2 tm td (facL L (grp6 tm) td) (facL LB (grp6 tm) td) c := by
  simp only [Bool.and_eq_true] at hs
  exact h tm (Nat.le_of_ble_eq_true hs.1.1) td (Nat.le_of_ble_eq_true hs.1.2) (Nat.le_of_ble_eq_true hs.2)

/-- Constants of the two machines. -/
def c7E : Nat → Nat → Nat → Nat → Nat := c6N 0
def c7I : Nat → Nat → Nat → Nat → Nat := c6N 3
theorem c6N_E {td : Nat} (h : td < 3) : c6N td = c7E := by funext n a b f; unfold c7E c6N; rw [ite_eq_left h, ite_eq_left (by decide)]
theorem c6N_I {td : Nat} (h : 3 ≤ td) : c6N td = c7I := by funext n a b f; unfold c7I c6N; rw [ite_eq_right (by omega), ite_eq_right (by decide)]

theorem tab1E (h : TableS1E) : Tab1 0 3 fX fXB c7E := fun tm htm td _ htd l cc a b f h1 h2 h3 h4 h5 h6 h7 => by
  have := h tm htm td htd (Nat.zero_le _) l cc a b f h1 h2 h3 h4 h5 h6 h7
  rw [c6N_E htd] at this; exact this
theorem tab1I (h : TableS1I) : Tab1 3 6 fX fXB c7I := fun tm htm td h0 htd l cc a b f h1 h2 h3 h4 h5 h6 h7 => by
  have := h tm htm td htd h0 l cc a b f h1 h2 h3 h4 h5 h6 h7
  rw [c6N_I h0] at this; exact this
theorem tab2E (h : TableS2E) : Tab2 0 3 mX mXB c7E := fun tm htm td _ htd ty l mk cc a b f h1 h2 h8 h3 h4 h5 h6 h7 => by
  have := h tm htm td htd (Nat.zero_le _) ty l mk cc a b f h1 h2 h8 h3 h4 h5 h6 h7
  rw [c6N_E htd] at this; exact this
theorem tab2I (h : TableS2I) : Tab2 3 6 mX mXB c7I := fun tm htm td h0 htd ty l mk cc a b f h1 h2 h8 h3 h4 h5 h6 h7 => by
  have := h tm htm td htd h0 ty l mk cc a b f h1 h2 h8 h3 h4 h5 h6 h7
  rw [c6N_I h0] at this; exact this

/-- Factor of a cell for the weights `wDN`: the weights become nearly whole numbers. -/
def cellEN (DK df dr td f r : Nat) : Nat :=
  match kdP DK df dr f r with
  | .rt _ _ => [53, 56, 25, 8, 50, 38].getD td 1 | .lt _ _ => [53, 56, 25, 8, 50, 38].getD td 1 | .kd => 1
  | .no => if absd f df * absd r dr = 2 then [60, 50, 54, 50, 13, 25].getD td 1 else 1

theorem RB.mkV {DK F R df dr : Nat} {val : Of → Nat} {E : Nat → Nat → Nat} {K : Nat} {H : PS → Nat → Nat} {X : Nat} (hv : ValOK val)
    (hs : (Nat.ble 1 K && Nat.blt df 8 && Nat.blt dr 8 && Nat.ble 1 DK) = true)
    (hX : S (List.range 8) (fun s => VF7 H (fileG val E K DK F R df dr) 8 ⟨0, 0, 0, 0⟩ 0 s) ≤ X) : RB DK F R df dr val K (R5.PP (eK7 E F R df dr)) H X := by
  simp only [Bool.and_eq_true] at hs
  exact RB.ofG hv E (Nat.le_of_ble_eq_true hs.1.1.1) (Nat.le_of_ble_eq_true hs.1.1.2) (Nat.le_of_ble_eq_true hs.1.2) (Nat.le_of_ble_eq_true hs.2) hX
theorem RB.mk1 {DK F R df dr : Nat} {val : Of → Nat} {e : Nat} {K : Nat} {H : PS → Nat → Nat} {X : Nat} (hv : ValOK val)
    (hs : (Nat.ble 1 K && Nat.blt dr 8) = true)
    (hX : S (List.range 8) (fun s => VF7 H (fileG1 val e K DK F R df dr) 8 ⟨0, 0, 0, 0⟩ 0 s) ≤ X) : RB DK F R df dr val K (EwB F R df dr e) H X := by
  simp only [Bool.and_eq_true] at hs
  exact RB.ofG1 hv e (Nat.le_of_ble_eq_true hs.1) (Nat.le_of_ble_eq_true hs.2) hX

/-- A pair of kings, at most one checker, with the check of the numbers. -/
theorem N1_pair {DK F R df dr p q z E0 e K v : Nat} {L LB : List (List (List Nat))} {g : Nat} {c : Nat → Nat → Nat → Nat → Nat}
    {X YT YF U : Nat} (hT : TabN1 (ktyp F R) (ktyp df dr) (facL L g (ktyp df dr)) (facL LB g (ktyp df dr)) c)
    (r0 : RB DK F R df dr (val0 (ktyp df dr)) 1000 (R5.PP (eK7 (cellEN DK df dr (ktyp df dr)) F R df dr)) (Hv (hF (facL L g (ktyp df dr)) c K)) X)
    (rT : RB DK F R df dr (valC (ktyp df dr) p q true) (1000 * (p * q)) (EwB F R df dr e) (Hv (hF (surL L LB g (ktyp df dr)) c K)) YT)
    (rF : RB DK F R df dr (valC (ktyp df dr) p q false) (1000 * (p * q)) (EwB F R df dr e) (Hv (hF (surL L LB g (ktyp df dr)) c K)) YF)
    (rU : RB DK F R df dr (valU (ktyp df dr) z) (1000 * z) (EwB F R df dr e) (Hv (hF (facL LB g (ktyp df dr)) c K)) U)
    (hE0 : Nat.beq E0 (R5.PP (eK7 (cellEN DK df dr (ktyp df dr)) F R df dr)) = true)
    (hs : (Nat.blt df 8 && Nat.blt dr 8 && Nat.ble 1 q && Nat.ble q p && Nat.ble 2 z && Nat.ble 1 e && Nat.ble 1 E0) = true)
    (hv : Nat.ble (32 * p * z * EwB F R df dr e * X + 32 * q * z * E0 * YT + 32 * q * z * E0 * YF + 6 * p * E0 * U)
      (v * (2 ^ 25 * 2 ^ K * p * z * E0 * EwB F R df dr e)) = true) : CardLE (PosS DK F R df dr) v := by
  simp only [Bool.and_eq_true] at hs
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hs
  have hE : 0 < EwB F R df dr e := PP_pos fun f r => by
    unfold eK7; split
    · decide
    · exact Nat.le_of_ble_eq_true h6
  rw [← Nat.eq_of_beq_eq_true hE0] at r0
  exact (pairN1 (Nat.le_of_ble_eq_true h1) (Nat.le_of_ble_eq_true h2) hT (Nat.le_of_ble_eq_true h3) (Nat.le_of_ble_eq_true h4) (Nat.le_of_ble_eq_true h5)
    (Nat.le_of_ble_eq_true h7) hE r0 rT rF rU).mono (fun _ h => h) (div_ble hv)

theorem N2_pair {DK F R df dr p q z e K v ρ : Nat} {L LB : List (List (List Nat))} {g : Nat} {c : Nat → Nat → Nat → Nat → Nat} {au : Nat → Au}
    {X YT YF U : Nat} (hT : TabN2 (ktyp F R) (ktyp df dr) (facL L g (ktyp df dr)) (facL LB g (ktyp df dr)) c) (hA : AuOK DK df dr au)
    (hX : S (List.range 8) (fun s => VF7 (Hv (hF (facL L g (ktyp df dr)) c K)) (fun f => fileP F R df dr f (au f)) 8 ⟨0, 0, 0, 0⟩ 0 s) ≤ X)
    (hYT : S (List.range 8) (fun s => VF7 (Hv (hF (surL L LB g (ktyp df dr)) c K)) (fileC2 p q true F R df dr e) 8 ⟨0, 0, 0, 0⟩ 0 s) ≤ YT)
    (hYF : S (List.range 8) (fun s => VF7 (Hv (hF (surL L LB g (ktyp df dr)) c K)) (fileC2 p q false F R df dr e) 8 ⟨0, 0, 0, 0⟩ 0 s) ≤ YF)
    (hU : S (List.range 8) (fun s => VF7 (Hv (hF (facL LB g (ktyp df dr)) c K)) (fileB2 F R df dr e z) 8 ⟨0, 0, 0, 0⟩ 0 s) ≤ U)
    (hρ : S (Chess.DC.pats DK (qs df dr)) (fun q => rT q.ty) ≤ ρ)
    (hs : (Nat.blt df 8 && Nat.blt dr 8 && Nat.ble 1 q && Nat.ble q p && Nat.ble 2 z && Nat.ble 1 e && Nat.ble 1 DK) = true)
    (hv : Nat.ble (16 * q * z * EwB F R df dr e * X + 16 * p * z * EwP F R df dr * (ρ * YT) + 16 * p * z * EwP F R df dr * (ρ * YF) +
      6 * q * z ^ 2 * EwP F R df dr * (ρ * U)) (v * (1600 * 2 ^ 20 * 2 ^ K * q * z * EwP F R df dr * EwB F R df dr e)) = true) :
    CardLE (PosP DK F R df dr) v := by
  simp only [Bool.and_eq_true] at hs
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hs
  exact (pairN2 (Nat.le_of_ble_eq_true h7) (Nat.le_of_ble_eq_true h1) (Nat.le_of_ble_eq_true h2) hT (Nat.le_of_ble_eq_true h3) (Nat.le_of_ble_eq_true h4)
    (Nat.le_of_ble_eq_true h5) (Nat.le_of_ble_eq_true h6) hA hX hYT hYF hU hρ).mono (fun _ h => h) (div_ble hv)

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

/-- Both parts of a pair. -/
theorem pairN_mk {DK F R df dr c1 c2 c : Nat} (h1 : CardLE (PosS DK F R df dr) c1) (h2 : CardLE (PosP DK F R df dr) c2)
    (hc : Nat.ble (c1 + c2) c = true) : PairN DK F R df dr c := PairN.of h1 h2 (Nat.le_of_ble_eq_true hc)

end Chess.R7
