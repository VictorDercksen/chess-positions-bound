import ChessSolve.Library.Part0
import ChessSolve.Library.Part1
import ChessSolve.Library.Part2
import ChessSolve.Library.Part3
import ChessSolve.Library.Part4
import ChessSolve.Library.Part5
import ChessSolve.Library.Part6
import ChessSolve.Library.Part7
import ChessSolve.Library.Part8
import ChessSolve.Library.Part9
import ChessSolve.Library.Part10
import ChessSolve.Library.Part11
import ChessSolve.Library.Part12
import ChessSolve.Library.Part13
import ChessSolve.Library.Part14
import ChessSolve.Library.Part15
import ChessSolve.Library.Part16
import ChessSolve.Library.Part17
import ChessSolve.Library.Part18
import ChessSolve.Library.Part19
import ChessSolve.Library.Part20
import ChessSolve.Library.Part21
import ChessSolve.Library.Part22
import ChessSolve.Library.Part23

/-! # A library of 11716 boxes, each with one certificate

Parts 0 to 5 are 3000 boxes from the search. Parts 6 to 23 are their images under reflection of the files, exchange of
the colours, and both, without duplicates. The images have certificates of their own, so no symmetry of the rules is used. -/

namespace Chess.Box

def library : List Entry := [lib0, lib1, lib2, lib3, lib4, lib5, lib6, lib7, lib8, lib9, lib10, lib11, lib12, lib13, lib14, lib15, lib16, lib17, lib18, lib19, lib20, lib21, lib22, lib23].flatten

/-- **Every position covered by an entry of the library is won for the side named in the entry.** -/
theorem library_sound {e : Entry} (he : e ∈ library) {p : Position} (hp : e.Covers p) :
    Wins e.winner p := by
  refine Entry.sound ?_ hp
  simp only [library, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain ⟨l, hl, h⟩ := he
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact List.all_eq_true.1 lib0_ok e h
  · exact List.all_eq_true.1 lib1_ok e h
  · exact List.all_eq_true.1 lib2_ok e h
  · exact List.all_eq_true.1 lib3_ok e h
  · exact List.all_eq_true.1 lib4_ok e h
  · exact List.all_eq_true.1 lib5_ok e h
  · exact List.all_eq_true.1 lib6_ok e h
  · exact List.all_eq_true.1 lib7_ok e h
  · exact List.all_eq_true.1 lib8_ok e h
  · exact List.all_eq_true.1 lib9_ok e h
  · exact List.all_eq_true.1 lib10_ok e h
  · exact List.all_eq_true.1 lib11_ok e h
  · exact List.all_eq_true.1 lib12_ok e h
  · exact List.all_eq_true.1 lib13_ok e h
  · exact List.all_eq_true.1 lib14_ok e h
  · exact List.all_eq_true.1 lib15_ok e h
  · exact List.all_eq_true.1 lib16_ok e h
  · exact List.all_eq_true.1 lib17_ok e h
  · exact List.all_eq_true.1 lib18_ok e h
  · exact List.all_eq_true.1 lib19_ok e h
  · exact List.all_eq_true.1 lib20_ok e h
  · exact List.all_eq_true.1 lib21_ok e h
  · exact List.all_eq_true.1 lib22_ok e h
  · exact List.all_eq_true.1 lib23_ok e h

end Chess.Box
