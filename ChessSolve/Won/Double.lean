import ChessSolve.Won.Region.Family
import ChessSolve.BoxCheck

/-!
The rook on b2 takes b1 or a2. The bishop on c3 then gives a second
check and the rook or queen on c1 or a3 protects the checking rook.
-/

namespace Chess.WonRegion.OA

/-- The board encodings agree on each square. -/
theorem cod_eq (x : Option Piece) : cod x = Chess.Box.enc x := by
  rcases x with _ | ⟨c, k⟩
  · rfl
  · cases c <;> cases k <;> rfl

/-- Either the region mask or a special choice supplies each requirement. -/
def covers (n : Nat) (o : Opt) : Bool :=
  allSq.all fun s =>
    Chess.Box.sub (A.G.A0 s) (Chess.Box.msk n s) ||
      o.any fun q => q.1 == s && Chess.Box.sub q.2 (Chess.Box.msk n s)

/-- Transfer a special choice to the strategy checker. -/
theorem covered {n o b} (h : covers n o = true) (hm : Mem A.G.A0 b) (ho : FitO b o) :
    Chess.Box.Mem n b := by
  intro s
  rw [← cod_eq]
  have hs := List.all_eq_true.mp h s (mem_all s)
  rw [Bool.or_eq_true] at hs
  rcases hs with a | a
  · exact Chess.Box.sub_spec a (hm s)
  · obtain ⟨⟨t, m⟩, ht, he⟩ := List.any_eq_true.mp a
    simp only [Bool.and_eq_true, beq_iff_eq] at he
    obtain ⟨rfl, he⟩ := he
    exact Chess.Box.sub_spec he (ho _ ht)

/-- Change the six masks around a1 and pack the square masks for Box. -/
def mateMask (vertical : Bool) (z : Sq) : Nat :=
  match z.val with
  | 1 => if vertical then 48 else 60
  | 2 => if vertical then 1 else 3072
  | 8 => if vertical then 60 else 48
  | 16 => if vertical then 3072 else 1
  | 9 => 1024
  | 18 => 512
  | _ => A.G.A0 z

def packed (vertical : Bool) : Nat := allSq.foldl (fun n s => n + (mateMask vertical s <<< (16 * s.val))) 0

/-- The first choice determines which of the two double checks mates. -/
theorem strategy {b : Board} (hm : Mem A.G.A0 b)
    (ho : ∀ it, it ∈ its → ∃ o, o ∈ it.2 ∧ FitO b o) :
    Wins .black ⟨b, .black, Low.noC, none⟩ := by
  obtain ⟨o, h, hf⟩ := ho its[0] (List.getElem_mem _)
  have hc : (its[0].2.all fun a => covers (packed false) a || covers (packed true) a) = true :=
    by decide +kernel
  have hv := List.all_eq_true.mp hc o h
  rw [Bool.or_eq_true] at hv
  rcases hv with h1 | h2
  · exact Chess.Box.box_sound (strict := true) (.node 9 1 none (.line 3) (.line 0) [])
      (packed false) 0 (by decide +kernel) _ (covered h1 hm hf) rfl (by intro e; cases e)
  · exact Chess.Box.box_sound (strict := true) (.node 9 8 none (.line 1) (.line 2) [])
      (packed true) 0 (by decide +kernel) _ (covered h2 hm hf) rfl (by intro e; cases e)

/-- Keep the position with Black to move on each board. -/
theorem positions {n} (hn : n ≤ Vs (Hh pm) (its.map (·.2)) 0) :
    Low.Many n (fun p => Reachable p ∧ Wins .black p ∧ p.board 0 = some ⟨.white, .king⟩) := by
  obtain ⟨f, hi, h⟩ := Fdat.size okF setting QC.reachable A.ok opn hn
  refine ⟨fun i => ⟨f i, .black, Low.noC, none⟩, fun i j e => hi i j (congrArg Position.board e), ?_⟩
  intro i
  obtain ⟨hr, tag, hm, ho⟩ := h i
  exact ⟨hr .black, strategy hm ho, tag.1⟩

end Chess.WonRegion.OA
