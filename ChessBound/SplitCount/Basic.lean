import ChessBound.Rules

/-! Concatenate two enumerations, using the truth of B to distinguish their images. -/
namespace Chess.SplitCount

variable {α : Type} {R A B : α → Prop} {m n : Nat}
  (f : Fin m → {x // R x ∧ A x ∧ B x}) (g : Fin n → {x // R x ∧ A x ∧ ¬ B x})

def join : Fin (m + n) → {x // R x ∧ A x} :=
  Fin.addCases (motive := fun _ => {x // R x ∧ A x})
    (fun i => ⟨(f i).val, (f i).property.1, (f i).property.2.1⟩)
    (fun j => ⟨(g j).val, (g j).property.1, (g j).property.2.1⟩)

/-- Indices in different blocks cannot name the same element. -/
theorem join_injective (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Injective (join f g) := by
  have ne (i j) : (f i).val ≠ (g j).val :=
    fun h => (g j).property.2.2 (h ▸ (f i).property.2.2)
  intro i j
  cases i using Fin.addCases <;> cases j using Fin.addCases <;>
    simp only [join, Fin.addCases_left, Fin.addCases_right, Subtype.mk.injEq]
  · exact fun h => congrArg (Fin.castAdd n) (hf (Subtype.ext h))
  · exact fun h => (ne _ _ h).elim
  · exact fun h => (ne _ _ h.symm).elim
  · exact fun h => congrArg (Fin.natAdd m) (hg (Subtype.ext h))

/-- Every parent element has an index in the block specified by B. -/
theorem join_surjective (hf : Function.Surjective f) (hg : Function.Surjective g) :
    Function.Surjective (join f g) := by
  rintro ⟨x, rx, hx⟩
  by_cases h : B x
  · obtain ⟨i, hi⟩ := hf ⟨x, rx, hx, h⟩
    exact ⟨i.castAdd n, by simp [join, hi]⟩
  · obtain ⟨j, hj⟩ := hg ⟨x, rx, hx, h⟩
    exact ⟨j.natAdd m, by simp [join, hj]⟩

end Chess.SplitCount

namespace Chess
open SplitCount
variable (A B : Position → Prop) (m n : Nat)

/-- Concatenate lower injections on complementary parts of A. -/
theorem reachable_split_lower
    (a : ∃ f : Fin m → {p : Position // Reachable p ∧ A p ∧ B p}, Function.Injective f)
    (b : ∃ f : Fin n → {p : Position // Reachable p ∧ A p ∧ ¬ B p}, Function.Injective f) :
    ∃ f : Fin (m + n) → {p : Position // Reachable p ∧ A p}, Function.Injective f := by
  obtain ⟨f, hf⟩ := a
  obtain ⟨g, hg⟩ := b
  exact ⟨join f g, join_injective f g hf hg⟩

/-- Encode the two parts of A into disjoint intervals. -/
theorem reachable_split_upper
    (a : ∃ f : {p : Position // Reachable p ∧ A p ∧ B p} → Fin m, Function.Injective f)
    (b : ∃ f : {p : Position // Reachable p ∧ A p ∧ ¬ B p} → Fin n, Function.Injective f) :
    ∃ f : {p : Position // Reachable p ∧ A p} → Fin (m + n), Function.Injective f := by
  classical
  obtain ⟨f, hf⟩ := a
  obtain ⟨g, hg⟩ := b
  refine ⟨fun p => if h : B p.val then
    (f ⟨p.val, p.property.1, p.property.2, h⟩).castAdd n
  else
    (g ⟨p.val, p.property.1, p.property.2, h⟩).natAdd m, ?_⟩
  rintro ⟨p, rp, ap⟩ ⟨q, rq, aq⟩ e
  have v := congrArg Fin.val e
  dsimp only at v
  split at v <;> split at v <;> simp only [Fin.val_castAdd, Fin.val_natAdd] at v
  · have eq := congrArg Subtype.val (hf (Fin.ext v))
    exact Subtype.ext eq
  · omega
  · omega
  · have eq := congrArg Subtype.val (hg (Fin.ext (Nat.add_left_cancel v)))
    exact Subtype.ext eq

/-- Concatenate bijections on complementary parts of A. -/
theorem reachable_split_exact
    (a : ∃ f : Fin m → {p : Position // Reachable p ∧ A p ∧ B p},
      Function.Injective f ∧ Function.Surjective f)
    (b : ∃ f : Fin n → {p : Position // Reachable p ∧ A p ∧ ¬ B p},
      Function.Injective f ∧ Function.Surjective f) :
    ∃ f : Fin (m + n) → {p : Position // Reachable p ∧ A p},
      Function.Injective f ∧ Function.Surjective f := by
  obtain ⟨f, hf, sf⟩ := a
  obtain ⟨g, hg, sg⟩ := b
  exact ⟨join f g, join_injective f g hf hg, join_surjective f g sf sg⟩

end Chess
