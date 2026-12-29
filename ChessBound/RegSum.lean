import ChessBound.RegEnd
import ChessBound.LowGraph

/-!
# Sums of families
-/

namespace Chess.Reg
open Chess.Low

/-- Reachable positions without castling rights, of a family. -/
def Fam (wk bk : Sq) (n : Nat) (p : Position) : Prop := Reachable p ∧ Tag wk bk n p.board

theorem king_sq {b : Board} {wk bk wk' bk' : Sq} {n n' : Nat} (h : Tag wk bk n b) (h' : Tag wk' bk' n' b) :
    n = n' := h.2.2.symm.trans h'.2.2

/-- Each board gives two positions. -/
theorem Mny.pos {wk bk : Sq} {n k : Nat} (h : Mny (fun b => RP Reachable b ∧ Tag wk bk n b) k) :
    Many (k + k) (Fam wk bk n) := by
  obtain ⟨g, h1, h2⟩ := h
  have one : ∀ t : Color, Many k fun p => Fam wk bk n p ∧ p.turn = t := fun t =>
    ⟨fun i => ⟨g i, t, noC, none⟩, fun i j e => h1 i j (congrArg Position.board e),
      fun i => ⟨⟨(h2 i).1 t, (h2 i).2⟩, rfl⟩⟩
  exact Many.add (one .white) (one .black)
    (fun p h h' => by have := h.2.symm.trans h'.2; cases this) (fun _ h => h.1) (fun _ h => h.1)

theorem many_final {n : Nat} {P : Position → Prop} (h : Many n P) (hP : ∀ p, P p → Reachable p) :
    ∃ g : Fin n → {p : Position // Reachable p}, Function.Injective g := by
  obtain ⟨g, h1, h2⟩ := h
  exact ⟨fun i => ⟨g i, hP _ (h2 i)⟩, fun i j e => h1 i j (congrArg Subtype.val e)⟩

end Chess.Reg
