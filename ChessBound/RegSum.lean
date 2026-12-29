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

/-- Kings, the number of white men and the number of boards. -/
structure Ent where
  wk : Sq
  bk : Sq
  nw : Nat
  n : Nat

def Ent.key (x : Ent) : Nat := x.wk.val + 64 * x.bk.val + 4096 * x.nw

/-- The sum over different families. -/
theorem sum_fam : ∀ (L : List Ent), (L.map Ent.key).Nodup →
    (∀ x, x ∈ L → Mny (fun b => RP Reachable b ∧ Tag x.wk x.bk x.nw b) x.n) →
    Many ((L.map fun x => x.n + x.n).sum) fun p => Reachable p ∧ ∃ x, x ∈ L ∧ Tag x.wk x.bk x.nw p.board
  | [], _, _ => Many.zero _
  | x :: L, hn, h => by
    rw [List.map_cons, List.nodup_cons] at hn
    rw [List.map_cons, List.sum_cons]
    refine Many.add (h x (by simp)).pos (sum_fam L hn.2 fun y hy => h y (by simp [hy])) ?_ ?_ ?_
    · rintro p ⟨-, h1⟩ ⟨-, y, hy, h2⟩
      apply hn.1
      refine List.mem_map.mpr ⟨y, hy, ?_⟩
      have a1 := (h1.1 _).mp ((h2.1 _).mpr rfl)
      have a2 := (h1.2.1 _).mp ((h2.2.1 _).mpr rfl)
      have a3 := h1.2.2.symm.trans h2.2.2
      rw [Ent.key, Ent.key, a1, a2, a3]
    · rintro p ⟨h0, h1⟩; exact ⟨h0, x, by simp, h1⟩
    · rintro p ⟨h0, y, hy, h1⟩; exact ⟨h0, y, by simp [hy], h1⟩

theorem ent_cons {x : Ent} {L : List Ent} (h : Mny (fun b => RP Reachable b ∧ Tag x.wk x.bk x.nw b) x.n)
    (h' : ∀ y, y ∈ L → Mny (fun b => RP Reachable b ∧ Tag y.wk y.bk y.nw b) y.n) :
    ∀ y, y ∈ x :: L → Mny (fun b => RP Reachable b ∧ Tag y.wk y.bk y.nw b) y.n := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl | hy
  · exact h
  · exact h' y hy

end Chess.Reg
