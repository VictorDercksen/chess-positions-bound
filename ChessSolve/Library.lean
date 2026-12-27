import ChessSolve.Library.Part0
import ChessSolve.Library.Part1
import ChessSolve.Library.Part2
import ChessSolve.Library.Part3
import ChessSolve.Library.Part4
import ChessSolve.Library.Part5

/-! # A library of 3000 boxes, each with one certificate -/

namespace Chess.Box

def library : List Entry := lib0 ++ lib1 ++ lib2 ++ lib3 ++ lib4 ++ lib5

/-- **Every position covered by an entry of the library is won for the side named in the entry.** -/
theorem library_sound {e : Entry} (he : e ∈ library) {p : Position} (hp : e.Covers p) :
    Wins e.winner p := by
  refine Entry.sound ?_ hp
  simp only [library, List.mem_append] at he
  rcases he with ((((h | h) | h) | h) | h) | h
  · exact List.all_eq_true.1 lib0_ok e h
  · exact List.all_eq_true.1 lib1_ok e h
  · exact List.all_eq_true.1 lib2_ok e h
  · exact List.all_eq_true.1 lib3_ok e h
  · exact List.all_eq_true.1 lib4_ok e h
  · exact List.all_eq_true.1 lib5_ok e h

end Chess.Box
