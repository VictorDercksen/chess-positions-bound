import ChessBound.Few.Classify
import ChessBound.Few.Reach

namespace Chess.Few

/-- Concatenate disjoint rows by keeping their row labels. -/
def grid {α β : Type} (xs : List α) (row : α → List β) : List (α × β) :=
  xs.flatMap fun x => (row x).map (Prod.mk x)

/-- A pair occurs exactly when both indices are allowed. -/
theorem grid_mem {α β : Type} {xs : List α} {row : α → List β} {x : α} {y : β} :
    (x, y) ∈ grid xs row ↔ x ∈ xs ∧ y ∈ row x := by
  simp [grid]

/-- Distinct labels and distinct entries in each row give distinct pairs. -/
theorem grid_nodup {α β : Type} {xs : List α} {row : α → List β}
    (hx : xs.Nodup) (hy : ∀ x, (row x).Nodup) : (grid xs row).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro x _
    apply List.pairwise_map.mpr
    exact (hy x).imp fun h e => h (congrArg Prod.snd e)
  · apply List.Pairwise.imp _ hx
    intro a b ne u hu v hv
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hu
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hv
    exact fun e => ne (congrArg Prod.fst e)

def pairs := grid allSq fun x => allSq.filter (far x)

def keys := grid [Color.white, Color.black] fun _ => pairs

/-- Each colour and ordered pair occurs at most once. -/
theorem distinct : keys.Nodup :=
  grid_nodup (by decide) fun _ =>
    grid_nodup allSq_nodup fun _ => List.Pairwise.filter _ allSq_nodup

/-- Exactly the separated pairs are listed, in both colours. -/
theorem member (c : Color) (x y : Sq) : (c, x, y) ∈ keys ↔ far x y = true := by
  cases c <;> simp [keys, pairs, grid_mem, mem_allSq]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
/-- Sum the 64 row lengths once and double for the turn. -/
theorem size : keys.length = 7224 := by
  have h : pairs.length = 3612 := by
    simp only [pairs, grid, List.length_flatMap, List.length_map]
    decide +kernel
  simp [keys, grid, h]

abbrev Target := {p : Position // Reachable p ∧ men p.board ≤ 2}

/-- Realise one key as a member of the required subtype. -/
def realise : {k // k ∈ keys} → Target
  | ⟨(c, x, y), hk⟩ =>
    let h := (member c x y).mp hk
    ⟨bare c x y, reach c x y h, Nat.le_of_eq (two (apart h))⟩

/-- Read back the turn and both kings to recover the key. -/
theorem unique : Function.Injective realise := by
  rintro ⟨⟨c, x, y⟩, h⟩ ⟨⟨d, u, v⟩, k⟩ e
  have p : bare c x y = bare d u v := congrArg Subtype.val e
  have cd : c = d := congrArg Position.turn p
  subst d
  have hx := (current (c := c) (x := x) (y := y) x).mpr rfl
  have hy := (previous (c := c) (apart ((member c x y).mp h)) y).mpr rfl
  rw [p] at hx hy
  have xu := (current x).mp hx
  have yv := (previous (apart ((member c u v).mp k)) y).mp hy
  exact Subtype.ext (by simp [xu, yv])

/-- Classifying any target produces a key that maps back to it. -/
theorem complete : Function.Surjective realise := by
  rintro ⟨p, hr, hm⟩
  obtain ⟨x, y, h, e⟩ := classify hr hm
  exact ⟨⟨(p.turn, x, y), (member _ _ _).mpr h⟩, Subtype.ext e⟩

/-- Index a list without repeats, then apply its bijection. -/
theorem enumerate {α β : Type} {l : List α} {n : Nat} (len : l.length = n)
    (nd : l.Nodup) (f : {x // x ∈ l} → β) (hi : Function.Injective f)
    (hs : Function.Surjective f) :
    ∃ g : Fin n → β, Function.Injective g ∧ Function.Surjective g := by
  subst n
  refine ⟨fun i => f ⟨l.get i, l.get_mem i⟩, ?_, ?_⟩
  · intro i j e
    have a : l.get i = l.get j := congrArg Subtype.val (hi e)
    exact Fin.ext (nd.getElem_inj.mp a)
  · intro b
    obtain ⟨⟨a, ha⟩, rfl⟩ := hs b
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp ha
    exact ⟨i, rfl⟩

end Chess.Few

namespace Chess

/-- Exactly 7,224 reachable positions have at most two men. -/
theorem reachable_men_card :
    ∃ g : Fin 7224 → {p : Position // Reachable p ∧ allSq.countP (fun s => (p.board s).isSome) ≤ 2},
      Function.Injective g ∧ Function.Surjective g :=
  Few.enumerate Few.size Few.distinct Few.realise Few.unique Few.complete

end Chess
