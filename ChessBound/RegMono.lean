import ChessBound.RegEnd

/-! An opening for windows of `c` men serves for windows of more men. -/

namespace Chess.Reg
open Chess.Low

theorem Opg.mono {P : Position → Prop} {f : Frame} {c c' : Nat} {ps : List Pro} {codes : List Nat} {T0 : Tm}
    {b0 : Board} {N0 N9 : Nat} {i j : Bool} (O : Opg P f c ps codes T0 b0 N0 N9 i j) (h : c ≤ c') :
    Opg P f c' ps codes T0 b0 N0 N9 i j where
  ok0 := O.ok0
  kn := O.kn
  codes := O.codes
  rel := O.rel
  mask := O.mask
  tmask := O.tmask
  nop := O.nop
  sp := by
    have := O.sp
    simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this ⊢
    obtain ⟨o, h1, h2, h3⟩ := this
    exact ⟨o, h1, Nat.le_trans h2 h, h3⟩

end Chess.Reg
