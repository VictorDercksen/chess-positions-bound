import ChessBound.HomePawns.Indexed

/-! A first numerical upper bound for C10. Remove the four rook squares
before indexing White, then remove White's two squares before indexing Black. -/
namespace Chess.HomePawns

def remaining (r : RookId) : List Sq :=
  (((freeSquares.erase (place r 0)).erase (place r 1)).erase (place r 2)).erase (place r 3)

def available (z : Key) : List Sq :=
  ((remaining z.r).erase (squares z.w).1).erase (squares z.w).2

def chooseTwo : List Sq → List (Sq × Sq)
  | [] => []
  | x :: xs =>
    xs.map (fun y => if x < y then (x,y) else (y,x)) ++ chooseTwo xs

private def triangular : Nat → Nat
  | 0 => 0
  | n+1 => n + triangular n

private theorem size (l : List Sq) : (chooseTwo l).length = triangular l.length := by
  induction l <;> simp_all [chooseTwo, triangular]

private theorem listed {x y : Sq} {l : List Sq} (lt : x < y) (a : x ∈ l) (b : y ∈ l) :
    (x,y) ∈ chooseTwo l := by
  induction l with
  | nil => contradiction
  | cons s l ih =>
    rw [chooseTwo, List.mem_append]
    rcases List.mem_cons.mp a with rfl|ax
    · have mem := (List.mem_cons.mp b).resolve_left (Fin.ne_of_gt lt)
      exact .inl (List.mem_map.mpr ⟨_, mem, by simp [lt]⟩)
    rcases List.mem_cons.mp b with rfl|b
    · have rev : ¬ y < x := fun hy => Fin.lt_irrefl x (Fin.lt_trans lt hy)
      exact .inl (List.mem_map.mpr ⟨x, ax, by simp [rev]⟩)
    exact .inr (ih ax b)

theorem remaining_size : ∀ r, (remaining r).length = 36 := by decide +kernel

private theorem in_remaining {j : PairId} {r : RookId}
    (clear : ∀ i, covers j (place r i) = false) (x : Sq) (hx : covers j x) :
    x ∈ remaining r := by
  have ne (i : Wing) : x ≠ place r i := by
    intro e; rw [e, clear] at hx; contradiction
  rw [remaining, List.mem_erase_of_ne (ne 3), List.mem_erase_of_ne (ne 2),
    List.mem_erase_of_ne (ne 1), List.mem_erase_of_ne (ne 0), free_iff]
  simp only [covers, Bool.or_eq_true, beq_iff_eq] at hx
  rcases hx with rfl|rfl
  · exact (pair_spec _).1
  · exact (pair_spec _).2.1

theorem Clear.available_size {z : Key} (hz : Clear z) : (available z).length = 34 := by
  have x := in_remaining hz.white (squares z.w).1 (by simp [covers, squares])
  have y := in_remaining hz.white (squares z.w).2 (by simp [covers, squares])
  have ne := Fin.ne_of_gt (pair_spec z.w).2.2
  have y' := (List.mem_erase_of_ne ne).mpr y
  rw [available, List.length_erase_of_mem y', List.length_erase_of_mem x, remaining_size]

theorem Clear.listed_white {z : Key} (hz : Clear z) :
    squares z.w ∈ chooseTwo (remaining z.r) := by
  exact listed (pair_spec _).2.2 (in_remaining hz.white _ (by simp [covers, squares]))
    (in_remaining hz.white _ (by simp [covers, squares]))

theorem Clear.listed_black {z : Key} (hz : Clear z) :
    squares z.b ∈ chooseTwo (available z) := by
  have mem (s : Sq) (hs : covers z.b s) : s ∈ available z := by
    have ne : ¬ covers z.w s := fun h => hz.apart s h hs
    simp only [covers, Bool.or_eq_true, beq_iff_eq, not_or] at ne
    rw [available, List.mem_erase_of_ne ne.2, List.mem_erase_of_ne ne.1]
    exact in_remaining hz.black _ hs
  exact listed (pair_spec _).2.2 (mem _ (by simp [covers, squares])) (mem _ (by simp [covers, squares]))

def whiteNumber (z : Key) := (chooseTwo (remaining z.r)).idxOf (squares z.w)
def blackNumber (z : Key) := (chooseTwo (available z)).idxOf (squares z.b)

theorem Clear.limits {z : Key} (hz : Clear z) : whiteNumber z < 630 ∧ blackNumber z < 561 := by
  have w := List.idxOf_lt_length_of_mem hz.listed_white
  have b := List.idxOf_lt_length_of_mem hz.listed_black
  rw [size, remaining_size] at w
  rw [size, hz.available_size] at b
  exact ⟨w,b⟩

private theorem id_eq {x y : PairId} {l : List (Sq × Sq)}
    (hx : squares x ∈ l) (hy : squares y ∈ l)
    (e : l.idxOf (squares x) = l.idxOf (squares y)) : x = y := by
  apply squares_inj
  have a := List.getElem_idxOf (List.idxOf_lt_length_of_mem hx)
  have b := List.getElem_idxOf (List.idxOf_lt_length_of_mem hy)
  rw [← a, ← b]
  simp only [e]

def compact (z : Key) (hz : Clear z) : Fin 28627830 :=
  ⟨(z.r.val * 630 + whiteNumber z) * 561 + blackNumber z,
   by have := hz.limits; omega⟩

theorem compact_inj {x y : Key} (hx : Clear x) (hy : Clear y)
    (eq : compact x hx = compact y hy) : x = y := by
  have a := hx.limits
  have b := hy.limits
  have n := congrArg Fin.val eq
  simp only [compact] at n
  have r : x.r = y.r := Fin.ext (by omega)
  have w : x.w = y.w := by
    have e : whiteNumber x = whiteNumber y := by omega
    have h := hy.listed_white
    unfold whiteNumber at e
    rw [← r] at h e
    exact id_eq hx.listed_white h e
  have same : available x = available y := by rw [available, available, r, w]
  have k : x.b = y.b := by
    have e : blackNumber x = blackNumber y := by omega
    have h := hy.listed_black
    unfold blackNumber at e
    rw [← same] at h e
    exact id_eq hx.listed_black h e
  cases x; cases y; simp only at r w k; cases r; cases w; cases k; rfl

end Chess.HomePawns
