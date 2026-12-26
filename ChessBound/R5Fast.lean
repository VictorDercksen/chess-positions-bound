import ChessBound.R5Pawn
/-!
# The form of the evaluation used in the kernel

A file is evaluated by a function `F` of 7 or more numbers, written out as one expression with shared parts. `AllEq` states
that it agrees with `genF`. A table of targets is written out in the same way, as a function of `F` and the vector.
-/

namespace Chess.R5
open Count

theorem pOp_congr (M : Nat → Nat) (c : Cell) {a b x b' x' : Nat} (hb : usesB c = true → b = b')
    (hx : usesX c = true → x = x') : pOp M c a b x = pOp M c a b' x' := by
  cases c with
  | fr e o pw => cases pw with
    | true => rw [hb rfl]; rfl
    | false => rfl
  | rr t e o w pw => cases pw with
    | true => rw [hb rfl]; rfl
    | false => rfl
  | ll t e o w pw => cases pw with
    | true => rw [hb rfl]; rfl
    | false => rfl
  | rs t e o w => rw [hx rfl]; rfl
  | ls t e o w => rw [hx rfl]; rfl
  | _ => rfl

theorem uF_plain (M : Nat → Nat) (cs : List Cell) (hc : plain cs = true) (n : Nat)
    (hn : cs.countP pawnCell ≤ n) (N N' : List Nat) (X X' : List (List Nat))
    (hN : ∀ t ≤ n, N.getD t 0 = N'.getD t 0) : uF M cs N X = uF M cs N' X' := by
  induction cs generalizing n N N' X X' with
  | nil => simp only [uF, headD_eq]; exact hN 0 (Nat.zero_le _)
  | cons c cs ih =>
    unfold plain at hc
    rw [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hc
    rw [List.countP_cons] at hn
    simp only [uF]
    rw [ih hc.2 n (by omega) N N' X X' hN]
    apply pOp_congr
    · intro hb
      rw [show pawnCell c = true by simp [pawnCell, hb], ite_eq_left rfl] at hn
      refine ih hc.2 (n - 1) (by omega) _ _ _ _ fun t ht => ?_
      rw [tail_getD, tail_getD]; exact hN _ (by omega)
    · intro hx; rw [hc.1] at hx; cases hx

theorem uF_congr (M : Nat → Nat) (cs : List Cell) (u J n : Nat) (hc : fits u cs J n = true)
    (N N' : List Nat) (X X' : List (List Nat)) (hN : ∀ t ≤ n, N.getD t 0 = N'.getD t 0)
    (hX : ∀ j ≤ J, ∀ t ≤ u, (X.getD j []).getD t 0 = (X'.getD j []).getD t 0) :
    uF M cs N X = uF M cs N' X' := by
  induction cs generalizing J n N N' X X' with
  | nil => simp only [uF, headD_eq]; exact hN 0 (Nat.zero_le _)
  | cons c cs ih =>
    simp only [uF]
    simp only [fits] at hc
    by_cases hx : usesX c = true
    · rw [ite_eq_left hx] at hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      rw [uF_plain M cs hc.1.1.2 n (by omega) N N' X X' hN]
      apply pOp_congr
      · intro hb; cases c <;> simp_all [usesX, usesB]
      · intro _
        refine uF_plain M cs hc.1.1.2 u hc.2 _ _ _ _ fun t ht => ?_
        rw [headD_eq, headD_eq]; exact hX 0 (Nat.zero_le _) t ht
    · rw [ite_eq_right hx] at hc
      by_cases hb : usesB c = true
      · rw [ite_eq_left hb] at hc
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
        have tl : ∀ t ≤ n - 1, N.tail.getD t 0 = N'.tail.getD t 0 := fun t ht => by
          rw [tail_getD, tail_getD]; exact hN _ (by omega)
        rcases hc.2 with h | h
        · rw [uF_plain M cs h.1 n (by omega) N N' X X' hN]
          exact pOp_congr M c (fun _ => uF_plain M cs h.1 (n - 1) (by omega) _ _ _ _ tl) fun h => (hx h).elim
        · have hf := fits_mono u cs (J - 1) (n - 1) h.2
          rw [show J - 1 + 1 = J by omega, show n - 1 + 1 = n by omega] at hf
          rw [ih J n hf N N' X X' hN hX]
          refine pOp_congr M c (fun _ => ih (J - 1) (n - 1) h.2 _ _ _ _ tl fun j hj t ht => ?_)
            fun h => (hx h).elim
          rw [tail_getD, tail_getD]; exact hX _ (by omega) t ht
      · rw [ite_eq_right hb] at hc
        rw [ih J n hc N N' X X' hN hX]
        exact pOp_congr M c (fun h => (hb h).elim) fun h => (hx h).elim

/-! ## Functions of many numbers -/

def Cur : Nat → Type
  | 0 => Nat
  | n + 1 => Nat → Cur n

/-- Application to a list. -/
def app : (n : Nat) → Cur n → List Nat → Nat
  | 0, v, _ => v
  | n + 1, f, l => app n (f (l.headD 0)) l.tail

/-- `f x₁ ... xₙ = g [x₁, ..., xₙ]` for all arguments. -/
def AllEq : (n : Nat) → Cur n → (List Nat → Nat) → Prop
  | 0, v, g => v = g []
  | n + 1, f, g => ∀ x, AllEq n (f x) fun l => g (x :: l)

theorem AllEq.app {n : Nat} {f : Cur n} {g : List Nat → Nat} (h : AllEq n f g) (l : List Nat)
    (hl : l.length = n) : app n f l = g l := by
  induction n generalizing g l with
  | zero => cases l with
    | nil => exact h
    | cons _ _ => simp at hl
  | succ n ih => cases l with
    | nil => simp at hl
    | cons x l => exact ih (h x) l (by simpa using hl)

/-- Entries of the table for the special cell: `j ≤ J`, `t ≤ u`. -/
def posX (J u : Nat) : List (Nat × Nat) :=
  (List.range (J + 1)).flatMap fun j => (List.range (u + 1)).map fun t => (j, t)

/-- The arguments of `F`: sums for 0 to 6 pawns, then (if `sp`) those with a white pawn on the special cell. -/
def args (sp : Bool) (J u : Nat) {n : Nat} (V : P Nat n) (R : Row) : List Nat :=
  (List.range 7).map (fun k => sm V (R.N.getD k [])) ++
    if sp then (List.range (J + 1)).flatMap fun j => (List.range (u + 1)).map fun t =>
      sm V ((R.X.getD j []).getD t []) else []

/-- `genF` as a function of the list of arguments. -/
def genL (M : Nat → Nat) (sp kg : Bool) (cs : List Cell) (J u : Nat) (l : List Nat) : Nat :=
  genF M kg cs ((List.range 7).map fun k => l.getD k 0)
    (if sp then (List.range (J + 1)).map fun j => (List.range (u + 1)).map fun t =>
      l.getD (7 + (j * (u + 1) + t)) 0 else [])

/-- Entry of a pawn state in the fast form. -/
def leafF (a : Nat) (F : Cur a) (s : Nat) (sp : Bool) (J u : Nat) {n : Nat} (V : P Nat n) (R : Row) : Nat :=
  rnd s (rep (8 * R.r)) (app a F (args sp J u V R))

theorem range_getD (n k : Nat) (f : Nat → Nat) (h : k < n) : ((List.range n).map f).getD k 0 = f k := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h]; rfl

theorem flat_getD (f : Nat → Nat → Nat) (J u j t : Nat) (hj : j < J) (ht : t < u) :
    ((List.range J).flatMap fun j => (List.range u).map fun t => f j t).getD (j * u + t) 0 = f j t := by
  induction J generalizing f j with
  | zero => omega
  | succ J ih =>
    rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    rw [List.getD_eq_getElem?_getD]
    cases j with
    | zero =>
      rw [List.getElem?_append_left (by simp; omega)]
      rw [Nat.zero_mul, Nat.zero_add, ← List.getD_eq_getElem?_getD]
      exact range_getD u t _ ht
    | succ j =>
      rw [List.getElem?_append_right (by simp [Nat.add_mul]; omega)]
      have := ih (fun j t => f (j + 1) t) j (by omega)
      rw [List.getD_eq_getElem?_getD] at this
      rw [← this]
      congr 2
      simp [Nat.add_mul]; omega

theorem leafF_eq {M : Nat → Nat} {sp kg : Bool} {cs : List Cell} {J u a s : Nat} {F : Cur a}
    (hF : AllEq a F (genL M sp kg cs J u)) (ha : a = 7 + if sp then (J + 1) * (u + 1) else 0)
    (hc : fileOK kg cs J u = true) (hsp : sp = false → plain cs = true) {n : Nat} (V : P Nat n) (R : Row) :
    leafF a F s sp J u V R = leafV M kg cs s V R := by
  unfold leafF leafV
  congr 1
  have hl : (args sp J u V R).length = a := by
    rw [ha]; unfold args
    have hsum : ∀ (l : List Nat) (c : Nat), (l.map fun _ => c).sum = l.length * c := by
      intro l c
      induction l with
      | nil => simp
      | cons _ l ih => rw [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.succ_mul, Nat.add_comm]
    cases sp <;> simp [List.length_flatMap, hsum]
  rw [hF.app _ hl]
  unfold genL genF
  have e1 : ∀ k < 7, ((List.range 7).map fun k => (args sp J u V R).getD k 0).getD k 0 =
      (R.N.map (sm V)).getD k 0 := by
    intro k hk
    rw [range_getD 7 k _ hk, map_getD _ _ _ [] _ (show sm V [] = 0 from rfl)]
    unfold args
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using hk), ← List.getD_eq_getElem?_getD,
      range_getD 7 k _ hk]
  simp only [fileOK, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hc
  obtain ⟨⟨_, hc2⟩, hc3⟩ := hc
  cases kg with
  | true =>
    simp only [ite_true]
    have hp : plain cs = true := by simpa using hc3
    have h0 : pIn M 0 = 0 := by
      unfold pIn
      show ((0 >>> _) &&& _) * _ = 0
      rw [Nat.zero_shiftRight, Nat.zero_and, Nat.zero_mul]
    congr 1
    refine uF_congr M cs u J 6 hc2 _ _ _ _ (fun t ht => ?_) (fun _ _ _ _ => rfl)
    rw [map_getD _ _ _ 0 _ h0, map_getD _ _ _ 0 _ h0, e1 t (by omega)]
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    cases sp with
    | false =>
      have hp := hsp rfl
      have : ∀ X X' : List (List Nat), uF M cs ((List.range 7).map fun k => (args false J u V R).getD k 0) X =
          uF M cs (R.N.map (sm V)) X' := by
        intro X X'
        have h1 := uF_congr M cs u J 6 hc2 _ _ [] [] (fun t ht => e1 t (by omega)) (fun _ _ _ _ => rfl)
        have h2 : ∀ N X, uF M cs N X = uF M cs N [] := by
          intro N X
          exact uF_plain M cs hp _ (Nat.le_refl _) N N X [] fun _ _ => rfl
        rw [h2 _ X, h2 _ X', h1]
      exact this _ _
    | true =>
      simp only [ite_true]
      refine uF_congr M cs u J 6 hc2 _ _ _ _ (fun t ht => e1 t (by omega)) (fun j hj t ht => ?_)
      have g1 : ((List.range (J + 1)).map fun j => (List.range (u + 1)).map fun t =>
          (args true J u V R).getD (7 + (j * (u + 1) + t)) 0).getD j [] =
          (List.range (u + 1)).map fun t => (args true J u V R).getD (7 + (j * (u + 1) + t)) 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]; rfl
      rw [g1, range_getD _ _ _ (by omega : t < u + 1)]
      unfold args
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
      simp only [List.length_map, List.length_range, Nat.add_sub_cancel_left, ite_true]
      rw [← List.getD_eq_getElem?_getD,
        flat_getD (fun j t => sm V ((R.X.getD j []).getD t [])) (J + 1) (u + 1) j t (by omega) (by omega),
        map_nil_getD (sm V), map_getD _ _ _ [] _ (show sm V [] = 0 from rfl)]

/-- One step in the fast form. -/
theorem VecOK.fast {n n' : Nat} {k m : Nat} {T T' : Tab} {rows : P Row n} {rr : P Nat n} {rr' : P Nat n'}
    {H : PS → Nat → Nat} (hH : ∀ π, π.dead → ∀ i, H π i = 0) {fl : Nat → Bool × List Cell}
    (hT : TabOK (7 - k) m T T' rows rr rr') {V : P Nat n'} {e : Nat} (hV : VecOK T' rr' V (VF H fl k) e)
    {M : Nat → Nat} (hM : MaskOK M) {kg sp : Bool} {cs : List Cell} (hf : fl (7 - k) = (kg, cs)) {J u s a : Nat}
    {F : Cur a} (hF : AllEq a F (genL M sp kg cs J u))
    (hc : (Nat.beq a (7 + if sp then (J + 1) * (u + 1) else 0) && (sp || plain cs) && Nat.ble (J + u) 5 &&
      fileOK kg cs J u && Nat.ble (fileGr kg cs + 1) (2 ^ s) && Nat.ble s 60) = true) :
    VecOK T rr (rows.map (leafF a F s sp J u V)) (VF H fl (k + 1)) (e * 2 ^ s) := by
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hc
  have := hV.step hH hT hM hf (Nat.le_of_ble_eq_true h3) h4 (Nat.le_of_ble_eq_true h5) (Nat.le_of_ble_eq_true h6)
  have e1 : leafF a F s sp J u V = leafV M kg cs s V := by
    funext R
    exact leafF_eq hF (Nat.eq_of_beq_eq_true h1) h4 (fun h => by rw [h] at h2; simpa using h2) V R
  rwa [e1]

end Chess.R5
