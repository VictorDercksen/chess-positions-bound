import ChessBound.Few.Four.Rights
import ChessBound.Few.Four.Trace

namespace Chess.Few.Four.Wings

abbrev Key := Color × Sq

def flags : Color → Castling
  | .white => ⟨true,true,false,false⟩
  | .black => ⟨false,false,true,true⟩

def left (c : Color) : Sq := if c == .white then 0 else 56
def right (c : Color) : Sq := if c == .white then 7 else 63

def pos (k : Key) : Position :=
  let c := k.1
  ⟨fun x => if x = k.2 then some ⟨c.opp,.king⟩
            else if x = Three.home c then some ⟨c,.king⟩
            else if x = left c ∨ x = right c then some ⟨c,.rook⟩
            else none, c, flags c, none⟩

def Covered (xs : List Key) := ∀ k ∈ xs, Reachable (pos k)

/-- Extend a list of games with a kernel-checked continuation. -/
theorem cons {k : Key} {xs : List Key} {n r : Nat}
    (base : Reachable (Low.dec n)) (ms : List Move)
    (ok : Low.play ms n = r ∧ r ≠ 0) (e : Low.same (Low.dec r) (pos k) = true)
    (rest : Covered xs) : Covered (k :: xs) := by
  intro i h
  rcases List.mem_cons.mp h with rfl|h
  · rw [← Low.eq_of_same e]
    exact Low.play_next base ok
  · exact rest i h

end Chess.Few.Four.Wings
