import ChessSolve.Enclosed.Part0
import ChessSolve.Enclosed.Part1
import ChessSolve.Enclosed.Part2
import ChessSolve.Enclosed.Part3

/-! # Mates of an enclosed king

928 boxes with White to move and their 928 mirror images with Black to move. The kings stand on a1 and a8
and are enclosed. A knight mates on c7 or b6 (c2 or b3). Every board of every box is won, without a
condition on the winner's king. The boxes are disjoint by construction; how many reachable positions they
hold is computed outside Lean, see `research/solve/REPORT.md`. -/

namespace Chess.Box

def enclosedW : List (Sq × Sq × Nat) := enc0 ++ enc1
def enclosedB : List (Sq × Sq × Nat) := enc2 ++ enc3

theorem enclosedW_sound {e} (he : e ∈ enclosedW) {p : Position} (hb : Mem e.2.2 p.board)
    (ht : p.turn = .white) : Wins .white p := by
  refine box_sound (strict := true) (.node e.1 e.2.1 none .knight (.knight e.2.1) []) e.2.2 56 ?_ p hb ht
    (fun h => by cases h)
  rcases List.mem_append.1 he with h | h
  · exact List.all_eq_true.1 enc0_ok e h
  · exact List.all_eq_true.1 enc1_ok e h

theorem enclosedB_sound {e} (he : e ∈ enclosedB) {p : Position} (hb : Mem e.2.2 p.board)
    (ht : p.turn = .black) : Wins .black p := by
  refine box_sound (strict := true) (.node e.1 e.2.1 none .knight (.knight e.2.1) []) e.2.2 0 ?_ p hb ht
    (fun h => by cases h)
  rcases List.mem_append.1 he with h | h
  · exact List.all_eq_true.1 enc2_ok e h
  · exact List.all_eq_true.1 enc3_ok e h

end Chess.Box
