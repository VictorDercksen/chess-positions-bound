import ChessBound.R5SpecialEval
import ChessBound.R5SpecialTab
/-!
# Positions where exactly one side may castle

The rook on the corner counts in the promotion excess of its side. King safety is not used here.
All numerical facts are checked by the kernel.
-/

namespace Chess.Count

set_option maxRecDepth 100000
set_option Elab.async false

theorem chkWR_append (u : Nat) (l l' : List Nat) (N : Nat) (h : chkWR u N l = true)
    (h' : chkWR u (N + l.length) l' = true) : chkWR u N (l ++ l') = true := by
  induction l generalizing N with
  | nil => simpa using h'
  | cons v l ih =>
    simp only [List.cons_append, chkWR, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, ih (N + 1) h.2 (by
      rwa [List.length_cons, ← Nat.add_assoc, Nat.add_right_comm] at h')⟩

theorem rt0 : chkWR 1 0 rookTab0 = true := by decide +kernel
theorem rt1 : chkWR 1 7 rookTab1 = true := by decide +kernel
theorem rt2 : chkWR 1 14 rookTab2 = true := by decide +kernel
theorem rt3 : chkWR 1 21 rookTab3 = true := by decide +kernel
theorem rt4 : chkWR 1 28 rookTab4 = true := by decide +kernel
theorem rt5 : chkWR 1 35 rookTab5 = true := by decide +kernel
theorem rt6 : chkWR 1 42 rookTab6 = true := by decide +kernel
theorem rt7 : chkWR 1 49 rookTab7 = true := by decide +kernel
theorem rt8 : chkWR 1 56 rookTab8 = true := by decide +kernel

theorem rookTab_ok : tabOKR 1 rookTab :=
  tabOKR_of_chk 1 (chkWR_append _ _ _ _ rt0 (chkWR_append _ _ _ _ rt1 (chkWR_append _ _ _ _ rt2
    (chkWR_append _ _ _ _ rt3 (chkWR_append _ _ _ _ rt4 (chkWR_append _ _ _ _ rt5
      (chkWR_append _ _ _ _ rt6 (chkWR_append _ _ _ _ rt7 rt8)))))))) (by decide)
    (by decide +kernel)

theorem matTab_ok0 : tabOKR 0 matTab := matTab_ok

/-- One prescribed rook of color `c`. -/
def oneRook (c : Color) : Color → Nat := fun d => if d = c then 1 else 0

/-- Material tables of the two sides. -/
def tabFor (c d : Color) : List Nat := if d = c then rookTab else matTab

theorem tabFor_ok (c d : Color) : tabOKR (oneRook c d) (tabFor c d) := by
  unfold oneRook tabFor
  by_cases h : d = c
  · rw [ite_eq_left h, ite_eq_left h]; exact rookTab_ok
  · rw [ite_eq_right h, ite_eq_right h]; exact matTab_ok0

/-- Value of a case with one counted rook of color `c`. -/
def parR (c : Color) (x : Par) : Nat :=
  patF (puT (tabFor c .white) 62) (pvT (tabFor c .black) 62) (cumL (pawnTab x.1))
    x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2

theorem case_cardR' (c : Color) (k : Case) (hk : k ∈ cases) (hu : k.pat.Rooks (oneRook c))
    (hN : 64 - k.par.2.1 - k.par.2.2.2.1 - k.par.2.2.2.2 < 62) :
    CardLE k.Has (parR c k.par) := by
  have h := case_cardR (oneRook c) k _ _ _ _ _ (case_good k hk) hu
  have hl : ∀ d, 62 ≤ (tabFor c d).length := by
    intro d; cases c <;> cases d <;> decide +kernel
  have h1 := hl .white
  have h2 := hl .black
  rw [patE2_eq (oneRook c) (tabFor_ok c .white) (tabFor_ok c .black) _ (getC (pawnTab k.cls))
      (chkC_ok (pawnTab_ok k.cls)) _ _ _ _ (by omega) (by omega),
    ← patF2_eq _ _ 62 _ _ (cumL_ok (pawnTab k.cls)) _ _ _ _ hN] at h
  exact h

/-- Data of the positions where only `c` may castle: with one or with both rooks. -/
def parOne : Color → Bool → Par
  | .white, false => (none, 2, 2, 0, 1)
  | .white, true => (none, 3, 3, 0, 1)
  | .black, false => (none, 2, 2, 1, 0)
  | .black, true => (none, 3, 3, 1, 0)

def oneN : Color → Bool → Nat
  | .white, false => 2043758565545210223368759661740204414451250
  | .white, true => 303875683703114312669626738261238190393483
  | .black, false => 2044227698989892531954719911468893736242730
  | .black, true => 303933289593499655109586342619426836050735

theorem one_w0 : parR .white (none, 2, 2, 0, 1) = oneN .white false := by decide +kernel
theorem one_w1 : parR .white (none, 3, 3, 0, 1) = oneN .white true := by decide +kernel
theorem one_b0 : parR .black (none, 2, 2, 1, 0) = oneN .black false := by decide +kernel
theorem one_b1 : parR .black (none, 3, 3, 1, 0) = oneN .black true := by decide +kernel

theorem one_val (c : Color) (q : Bool) : parR c (parOne c q) = oneN c q := by
  cases c <;> cases q
  · exact one_w0
  · exact one_w1
  · exact one_b0
  · exact one_b1

theorem one_rooks (c : Color) (q : Bool) (k : Case) (hk : k ∈ cases) (h : k.par = parOne c q) :
    k.pat.Rooks (oneRook c) := by
  have h1 : [Color.white, .black].all (fun c => [false, true].all fun q => cases.all fun k =>
      !(decide (k.par = parOne c q)) || [Color.white, .black].all fun d =>
        Nat.ble (oneRook c d)
          (S sqs fun s => if k.pat.fix s = some (some ⟨d, .rook⟩) then 1 else 0)) = true := by
    decide +kernel
  simp only [List.all_eq_true] at h1
  have := h1 c (by cases c <;> simp) q (by cases q <;> simp) k hk
  rw [h] at this
  simp only [decide_true, Bool.not_true, Bool.false_or, List.all_eq_true] at this
  intro d
  exact Nat.le_of_ble_eq_true (this d (by cases d <;> simp))

/-- Positions of a case in which only `c` may castle. -/
theorem one_card (c : Color) (q : Bool) (k : Case) (hk : k ∈ cases) (h : k.par = parOne c q) :
    CardLE k.Has (oneN c q) := by
  have := case_cardR' c k hk (one_rooks c q k hk h) (by rw [h]; cases c <;> cases q <;> decide)
  rwa [h, one_val] at this

end Chess.Count
