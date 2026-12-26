import ChessBound.CountRung2
/-!
# Boards with a safe king: classes that depend on the square only

Here a man beside the king's file is restricted only if it stands next to the king or a knight's
move away. Rays are followed on the king's file only. So the weight of a shape is a product over
the files, and contents of squares can be prescribed file by file.
-/

namespace Chess.Count

/-! ## Weights of the files beside the king -/

/-- Rays that are used at distance `i`: only the adjacent squares. -/
def loc (i : Nat) : St := ⟨i == 1, i == 1, i == 1⟩

def cellL (c : Color) (r i y : Nat) (a : Sh) : Nat :=
  if okS c r i y a then
    if (i == 1 && y == r + i) || (i == 1 && y == r) || (i == 1 && y + i == r) then
      (if a = .m then 3 else 4)
    else if kn r i y then (if a = .m then 7 else 8) else 1
  else 0

/-- Number of adjacent squares on the files `1, ..., n` of a side. -/
def adL (r n : Nat) : Nat :=
  if n = 0 then 0 else 1 + (if r + 1 ≤ 7 then 1 else 0) + (if 1 ≤ r then 1 else 0)

/-- Weight of a side, files listed from the farthest to the nearest. -/
def sideW (c : Color) (r : Nat) : List (List Sh) → Nat
  | [] => 1
  | col :: R => wprod ((List.range 8).map (cellL c r (R.length + 1))) col * sideW c r R

/-- Factor that makes the product of the common factors equal to `2 ^ 18`. -/
def endL (r n : Nat) : Nat := 4 ^ (3 - adL r n) * 8 ^ (4 - knT r n)

/-- Positions of the men of a side with their classes. -/
def posL (r f : Nat) (δ : Bool) : List (List Sh) → List (Cls × Sq)
  | [] => []
  | col :: R => posAt (cls r (R.length + 1) (loc (R.length + 1))) (gAt f δ (R.length + 1)) 0 col ++
      posL r f δ R

/-- Weight 4 squares at distance `i`. -/
def adQ (r i y : Nat) : Nat :=
  if (i == 1 && y == r + i) || (i == 1 && y == r) || (i == 1 && y + i == r) then 1 else 0

theorem adQ_sum (r i : Nat) (hr : r < 8) (h7 : i ≤ 7) :
    S (List.range 8) (adQ r i) = if i = 1 then adL r 1 else 0 := by
  have h : ∀ r < 8, ∀ i < 8, S (List.range 8) (adQ r i) = if i = 1 then adL r 1 else 0 := by
    decide +kernel
  exact h r hr i (by omega)

theorem colL_rel (c : Color) (r i : Nat) (g : Fin 8) (hr : r < 8) (h7 : i ≤ 7)
    (col : List Sh) (hl : col.length = 8)
    (hok : ∀ y a, col[y]? = some a → okS c r i y a = true) :
    let p := posAt (cls r i (loc i)) g 0 col
    wprod ((List.range 8).map (cellL c r i)) col * (4 ^ p.countP isJ * 8 ^ p.countP isH) =
      3 ^ p.countP isJ * 7 ^ p.countP isH *
        (4 ^ (if i = 1 then adL r 1 else 0) * 8 ^ S (List.range 8) fun y => (kn r i y).toNat) := by
  intro p
  have hw : wprod ((List.range 8).map (cellL c r i)) col = wAt (cellL c r i) 0 col :=
    wprod_range _ _ hl
  have hrel := wAt_rel (cellL c r i) (cls r i (loc i)) g (adQ r i) (fun y => (kn r i y).toNat)
    col 0 (by
      intro y a ha
      rw [Nat.zero_add]
      have hk := hok y a ha
      unfold cellL cls adQ loc
      rw [hk]
      simp only [ite_true]
      by_cases c1 : (i == 1 && y == r + i) = true
      · have hkn : kn r i y = false := by
          simp only [Bool.and_eq_true, beq_iff_eq] at c1
          simp only [kn, Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne]; omega
        simp only [c1, hkn, Bool.true_or, ite_true]
        cases a <;> simp
      · by_cases c2 : (i == 1 && y == r) = true
        · have hkn : kn r i y = false := by
            simp only [Bool.and_eq_true, beq_iff_eq] at c2
            simp only [kn, Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne]; omega
          simp only [c1, c2, hkn, Bool.true_or, Bool.or_true, ite_true, ite_false, Bool.false_eq_true]
          cases a <;> simp
        · by_cases c3 : (i == 1 && y + i == r) = true
          · have hkn : kn r i y = false := by
              simp only [Bool.and_eq_true, beq_iff_eq] at c3
              simp only [kn, Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne]; omega
            simp only [c1, c2, c3, hkn, Bool.or_true, ite_true, ite_false, Bool.false_eq_true]
            cases a <;> simp
          · simp only [c1, c2, c3, Bool.or_false, ite_false, Bool.false_eq_true]
            cases hkn : kn r i y <;> cases a <;> simp)
  rw [sAt_eq, sAt_eq, hl, ← List.range_eq_range', adQ_sum r i hr h7] at hrel
  rw [hw, hrel]

theorem sideL_rel (c : Color) (r f : Nat) (δ : Bool) (hr : r < 8) (R : List (List Sh))
    (h7 : R.length ≤ 7) (hok : okSide c r R) :
    sideW c r R * (4 ^ (posL r f δ R).countP isJ * 8 ^ (posL r f δ R).countP isH) =
    3 ^ (posL r f δ R).countP isJ * 7 ^ (posL r f δ R).countP isH *
      (4 ^ adL r R.length * 8 ^ knT r R.length) := by
  induction R with
  | nil => simp [sideW, posL, knT, adL]
  | cons col R ih =>
    simp only [List.length_cons] at h7
    obtain ⟨hl, h1, h2⟩ := hok
    have e1 := ih (by omega) h2
    have e2 := colL_rel c r (R.length + 1) (gAt f δ (R.length + 1)) hr (by omega) col hl h1
    have e3 : adL r (R.length + 1) = (if R.length + 1 = 1 then adL r 1 else 0) + adL r R.length := by
      by_cases h0 : R.length = 0
      · simp [h0, adL]
      · simp [h0, adL]
    simp only at e2
    simp only [sideW, posL, List.countP_append, Nat.pow_add, List.length_cons, knT, e3]
    have := congr (congrArg (· * ·) e2) e1
    calc _ = _ := by ac_rfl
      _ = _ := this
      _ = _ := by ac_rfl

theorem adL_le (r n : Nat) : adL r n ≤ 3 := by unfold adL; repeat' split
                                               all_goals omega

/-- Weight of a side in terms of its classes. -/
theorem sideL_rel' (c : Color) (r f : Nat) (δ : Bool) (hr : r < 8) (R : List (List Sh))
    (h7 : R.length ≤ 7) (hok : okSide c r R) :
    sideW c r R * endL r R.length *
      (4 ^ (posL r f δ R).countP isJ * 8 ^ (posL r f δ R).countP isH) =
    3 ^ (posL r f δ R).countP isJ * 7 ^ (posL r f δ R).countP isH * 2 ^ 18 := by
  have h := sideL_rel c r f δ hr R h7 hok
  have h1 := knT_le r R.length hr (by omega)
  have h2 := adL_le r R.length
  have e : 4 ^ adL r R.length * 8 ^ knT r R.length * endL r R.length = 2 ^ 18 := by
    unfold endL
    have a1 : 4 ^ adL r R.length * 4 ^ (3 - adL r R.length) = 4 ^ 3 := by
      rw [← Nat.pow_add]; congr 1; omega
    have a2 : 8 ^ knT r R.length * 8 ^ (4 - knT r R.length) = 8 ^ 4 := by
      rw [← Nat.pow_add]; congr 1; omega
    calc _ = (4 ^ adL r R.length * 4 ^ (3 - adL r R.length)) *
        (8 ^ knT r R.length * 8 ^ (4 - knT r R.length)) := by ac_rfl
      _ = 2 ^ 18 := by rw [a1, a2]
  rw [← e]
  calc _ = (sideW c r R * (4 ^ (posL r f δ R).countP isJ *
        8 ^ (posL r f δ R).countP isH)) * endL r R.length := by ac_rfl
    _ = _ := by rw [h]; ac_rfl

def posAllL (r f : Nat) (g : Fin 8) (col : List Sh) (R L : List (List Sh)) : List (Cls × Sq) :=
  posK r g col ++ (posL r f true R ++ posL r f false L)

theorem allL_rel (c : Color) (r f : Nat) (hr : r < 8) (g : Fin 8) (col : List Sh)
    (R L : List (List Sh)) (h1 : okKing r col) (h2 : R.length ≤ 7) (h3 : okSide c r R)
    (h4 : L.length ≤ 7) (h5 : okSide c r L) :
    let p := posAllL r f g col R L
    kingW1 r col * ((sideW c r R * endL r R.length) * (sideW c r L * endL r L.length)) *
      (4 ^ p.countP isJ * 8 ^ p.countP isH) =
    3 ^ p.countP isJ * 7 ^ p.countP isH * 2 ^ 40 := by
  intro p
  have e1 := king_rel r hr g col h1
  have e2 := sideL_rel' c r f true hr R h2 h3
  have e3 := sideL_rel' c r f false hr L h4 h5
  simp only [p, posAllL, List.countP_append, Nat.pow_add]
  have := congr (congrArg (· * ·) e1) (congr (congrArg (· * ·) e2) e3)
  calc _ = _ := by ac_rfl
    _ = _ := this
    _ = _ := by rw [show 2 ^ 40 = 2 ^ 4 * (2 ^ 18 * 2 ^ 18) from rfl]; ac_rfl

/-! ## Numbers of men per class -/

theorem sideL_counts (r f : Nat) (δ : Bool) (hr : r < 8) (R : List (List Sh))
    (h7 : R.length ≤ 7) (hl : ∀ col ∈ R, col.length = 8) :
    (posL r f δ R).countP (fun p => isO p.1) ≤ (if R.length = 0 then 0 else 1) ∧
    (posL r f δ R).countP (fun p => isG p.1) ≤ (if R.length = 0 then 0 else 2) ∧
    (posL r f δ R).countP isH ≤ knT r R.length := by
  induction R with
  | nil => simp [posL]
  | cons col R ih =>
    simp only [List.length_cons] at h7
    obtain ⟨i1, i2, i3⟩ := ih (by omega) (fun c hc => hl c (by simp [hc]))
    have hl := hl col (by simp)
    simp only [posL, List.countP_append, List.length_cons, knT]
    rw [ite_eq_right (Nat.succ_ne_zero _), ite_eq_right (Nat.succ_ne_zero _)]
    generalize hi : R.length + 1 = i at *
    generalize gAt f δ i = g
    have key : ∀ (q : Cls → Bool) (w : Nat → Nat),
        (∀ y, q (cls r i (loc i) y) = true → 1 ≤ w y) →
        (posAt (cls r i (loc i)) g 0 col).countP (fun p => q p.1) ≤ S (List.range 8) w := by
      intro q w h
      have := posAt_countP_le (cls r i (loc i)) g q w col 0 (by
        intro j _ _ _ hq; rw [Nat.zero_add] at hq ⊢; exact h j hq)
      rwa [sAt_eq, hl, ← List.range_eq_range'] at this
    have k1 := key isO (fun y => (isO (cls r i (loc i) y)).toNat) (fun y h => by simp [h])
    have k2 := key isG (fun y => (isG (cls r i (loc i) y)).toNat) (fun y h => by simp [h])
    have k3 := key (fun q => decide (q = .H)) (fun y => (decide (cls r i (loc i) y = .H)).toNat)
      (fun y h => by simp [of_decide_eq_true h])
    have e : (fun p : Cls × Sq => decide (p.1 = .H)) = isH := rfl
    rw [e] at k3
    have num : ∀ r < 8, ∀ i < 8,
        S (List.range 8) (fun y => (isO (cls r i (loc i) y)).toNat) ≤ (if i = 1 then 1 else 0) ∧
        S (List.range 8) (fun y => (isG (cls r i (loc i) y)).toNat) ≤ (if i = 1 then 2 else 0) ∧
        S (List.range 8) (fun y => (decide (cls r i (loc i) y = .H)).toNat) ≤
          S (List.range 8) (fun y => (kn r i y).toNat) := by decide +kernel
    obtain ⟨n1, n2, n3⟩ := num r hr i (by omega)
    by_cases h0 : R.length = 0
    · have : i = 1 := by omega
      simp only [this, h0, ite_true] at *
      omega
    · have h1 : ¬ i = 1 := by omega
      have h2 : ¬ i = 0 := by omega
      simp only [h1, h2, h0, ite_false] at *
      omega

/-! ## Tags -/

section
variable {b : Board} {c : Color} {f r : Fin 8}

theorem tag_sideL (h : KB b c f r) (δ : Bool) (n : Nat) (hn : n ≤ nSide f.val δ) :
    ∀ p ∈ posL r.val f.val δ (sideB c b f.val δ n), tagOf p.2 (b p.2) ∈ opts (G2 c) p := by
  induction n with
  | zero => intro p hp; cases hp
  | succ n ih =>
    intro p hp
    simp only [sideB, posL, List.mem_append, sideB_length] at hp
    rcases hp with hp | hp
    · obtain ⟨y, hy, rfl⟩ := mem_posAt hp
      rw [Nat.zero_add]
      obtain ⟨hy8, hm⟩ := colB_get' hy
      have hval : ∀ j, j ≤ n + 1 → ((gAt f.val δ j).val : Int) = f.val + sg δ * j :=
        fun j hj => gAt_val (by omega)
      have near : ∀ d : Int, n + 1 = 1 → (y : Int) - r.val = d → ∀ p,
          b (sqN (gAt f.val δ (n + 1)) y) = some p →
          firstMan b (ray (sqN f r.val) (sg δ, d)) = some p := by
        intro d hn1 hd p hp
        refine first_on_ray h (sg δ, d) 1 (by omega) (by omega) (gAt f.val δ)
          (fun j => if j = 1 then y else r.val) ?_ ?_ ?_ p ?_
        · intro j _ _; split <;> omega
        · intro j h1 h2
          have : j = 1 := by omega
          subst this
          rw [hval 1 (by omega)]
          rw [ite_eq_left rfl]
          constructor
          · simp
          · simp only [Int.ofNat_one, Int.one_mul]; omega
        · intro j h1 h2; omega
        · rw [hn1] at hp; simpa using hp
      apply tag_opts c _ _ hm.symm
      · intro hc
        simp only at hc ⊢
        have hk : kn r.val (n + 1) y = true := by
          unfold cls at hc
          repeat' split at hc
          all_goals first | (cases hc; done) | assumption
        apply h.un.knight (sg δ * ((n + 1 : Nat) : Int), (y : Int) - r.val)
        · simp only [kn, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hk
          rcases hk with ⟨hn1, hk⟩ | ⟨hn1, hk⟩
          · have : (y : Int) - r.val = 2 ∨ (y : Int) - r.val = -2 := by omega
            rw [hn1]
            rcases this with e | e <;> rw [e] <;> cases δ <;> simp [sg, knightDirs]
          · have : (y : Int) - r.val = 1 ∨ (y : Int) - r.val = -1 := by omega
            rw [hn1]
            rcases this with e | e <;> rw [e] <;> cases δ <;> simp [sg, knightDirs]
        · exact shift_sqN f r _ y hy8 _ (by rw [hval _ (Nat.le_refl _)]) (by simp only; omega)
      · intro hc
        simp only at hc ⊢
        have hk : n + 1 = 1 ∧ y = r.val := by
          unfold cls loc at hc
          repeat' split at hc
          all_goals first | (cases hc; done) | (rename_i hh; simpa using hh)
        have hu := h.un.rook (sg δ, 0) (by cases δ <;> simp [sg, rookDirs])
        have key := near 0 hk.1 (by omega)
        exact ⟨fun e => hu.1 (key _ e), fun e => hu.2 (key _ e)⟩
      · intro hc
        simp only at hc ⊢
        have hk : n + 1 = 1 ∧ ((y : Int) - r.val = 1 ∨ (y : Int) - r.val = -1) := by
          unfold cls loc at hc
          repeat' split at hc
          all_goals first
            | (cases hc; done)
            | (rename_i hh; simp only [Bool.and_eq_true, beq_iff_eq] at hh; omega)
        rcases hk with ⟨h1, hk | hk⟩
        · have hu := h.un.bishop (sg δ, 1) (by cases δ <;> simp [sg, bishopDirs])
          have key := near 1 h1 hk
          exact ⟨fun e => hu.1 (key _ e), fun e => hu.2 (key _ e)⟩
        · have hu := h.un.bishop (sg δ, -1) (by cases δ <;> simp [sg, bishopDirs])
          have key := near (-1) h1 hk
          exact ⟨fun e => hu.1 (key _ e), fun e => hu.2 (key _ e)⟩
    · exact ih (by omega) p hp

theorem posL_snd (δ : Bool) (n : Nat) :
    (posL r.val f.val δ (sideB c b f.val δ n)).map Prod.snd =
      ((sideFs f.val δ n).flatMap fileSqs).filter (isM c b) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sideB, posL, List.map_append, ih, sideFs, List.flatMap_cons, List.filter_append,
      sideB_length, posAt_colB]

/-- Positions of the men of a board with their local classes. -/
def posBL (c : Color) (b : Board) (f r : Fin 8) : List (Cls × Sq) :=
  posAllL r.val f.val f (colB c b f) (sideB c b f.val true (7 - f.val)) (sideB c b f.val false f.val)

theorem posBL_snd : (posBL c b f r).map Prod.snd = (posB c b f r).map Prod.snd := by
  rw [posB_snd]
  unfold posBL posAllL posK sqsK filesK
  simp only [List.map_append, posL_snd, posAt_colB, List.flatMap_cons, List.flatMap_append,
    List.filter_append]

/-- The tags do not depend on the classes. -/
theorem tagsL : (posBL c b f r).map (fun p => tagOf p.2 (b p.2)) =
    (posB c b f r).map fun p => tagOf p.2 (b p.2) := by
  have h := congrArg (List.map fun s => tagOf s (b s)) (posBL_snd (c := c) (b := b) (f := f) (r := r))
  rw [List.map_map, List.map_map] at h
  exact h

end

end Chess.Count
