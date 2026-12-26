import ChessBound.Rules
import ChessBound.CountTabCC
/-!
# Reading the table of letter bounds
-/

namespace Chess.Count

def get4 (t : List (List (List (List Nat)))) (K a b m : Nat) : Nat :=
  (((t.getD K []).getD a []).getD b []).getD m 0

/-- Bound on the weighted letterings read from a table. -/
def ccOf (t : List (List (List (List Nat)))) (c : Color) (K a b m : Nat) : Nat :=
  match c with
  | .black => get4 t K a b m
  | .white => get4 t K b a m

/-- All rows of a table are short enough. -/
def shortOK (t : List (List (List (List Nat)))) : Bool :=
  Nat.ble t.length 31 && t.all fun x => Nat.ble x.length 9 && x.all fun y => Nat.ble y.length 9 &&
    y.all fun z => Nat.ble z.length 9

theorem getD_out {α : Type} (l : List α) (n i : Nat) (d : α) (h : Nat.ble l.length n = true)
    (hi : n ≤ i) : l.getD i d = d := by
  have := Nat.le_of_ble_eq_true h
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl

theorem get4_zero {t : List (List (List (List Nat)))} (h : shortOK t = true) (K a b m : Nat)
    (hb : 30 < K ∨ 8 < a ∨ 8 < b ∨ 8 < m) : get4 t K a b m = 0 := by
  unfold shortOK at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  have mem : ∀ {α : Type} (l : List (List α)) (i : Nat), l.getD i [] = [] ∨ l.getD i [] ∈ l := by
    intro α l i
    rw [List.getD_eq_getElem?_getD]
    cases hh : l[i]? with
    | none => left; rfl
    | some x => right; exact List.mem_of_getElem? hh
  have g1 : 30 < K → t.getD K [] = [] := fun h => getD_out t 31 K _ h1 (by omega)
  unfold get4
  rcases mem t K with e | e
  · rw [e]; rfl
  · obtain ⟨h3, h4⟩ := h2 _ e
    by_cases ha : 8 < a
    · rw [getD_out _ 9 a [] h3 (by omega)]; rfl
    · rcases mem (t.getD K []) a with e2 | e2
      · rw [e2]; rfl
      · obtain ⟨h5, h6⟩ := h4 _ e2
        by_cases hb' : 8 < b
        · rw [getD_out _ 9 b [] h5 (by omega)]; rfl
        · rcases mem ((t.getD K []).getD a []) b with e3 | e3
          · rw [e3]; rfl
          · by_cases hm : 8 < m
            · exact getD_out _ 9 m 0 (h6 _ e3) (by omega)
            · rw [g1 (by omega)]; rfl

theorem ccOf_zero {t : List (List (List (List Nat)))} (h : shortOK t = true) (c : Color) :
    ∀ K a b m, 30 < K ∨ 8 < a ∨ 8 < b ∨ 8 < m → ccOf t c K a b m = 0 := by
  intro K a b m hb
  cases c
  · exact get4_zero h K b a m (by omega)
  · exact get4_zero h K a b m hb

end Chess.Count
