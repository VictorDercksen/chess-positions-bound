import ChessBound.CountWeight
/-!
# Boards with a safe king: shapes, classes and codes
-/

namespace Chess.Count

/-! ## Numbers of men per class -/

theorem posAt_countP_le (cl : Nat → Cls) (g : Fin 8) (q : Cls → Bool) (w : Nat → Nat)
    (col : List Sh) (y : Nat)
    (h : ∀ j a, col[j]? = some a → a = .m → q (cl (y + j)) = true → 1 ≤ w (y + j)) :
    (posAt cl g y col).countP (fun p => q p.1) ≤ sAt w y col := by
  induction col generalizing y with
  | nil => simp [posAt]
  | cons a col ih =>
    have h0 := h 0 a rfl
    have h1 := ih (y + 1) (fun j a' hj ha hq => by
      have := h (j + 1) a' (by simpa using hj) ha (by rwa [show y + (j + 1) = y + 1 + j by omega])
      rwa [show y + (j + 1) = y + 1 + j by omega] at this)
    simp only [posAt, List.countP_append, sAt]
    refine Nat.add_le_add ?_ h1
    by_cases ha : a = .m
    · by_cases hq : q (cl y) = true
      · simpa [ha, hq] using h0 ha hq
      · simp [ha, hq]
    · simp [ha]

theorem mem_posAt {cl : Nat → Cls} {g : Fin 8} {col : List Sh} {y : Nat} {p : Cls × Sq}
    (h : p ∈ posAt cl g y col) : ∃ j, col[j]? = some .m ∧ p = (cl (y + j), sqN g (y + j)) := by
  induction col generalizing y with
  | nil => cases h
  | cons a col ih =>
    simp only [posAt, List.mem_append] at h
    rcases h with h | h
    · split at h
      · rename_i ha
        rw [List.mem_singleton] at h
        exact ⟨0, by simp [ha], h⟩
      · cases h
    · obtain ⟨j, h1, h2⟩ := ih h
      exact ⟨j + 1, by simpa using h1, by rw [h2, show y + (j + 1) = y + 1 + j by omega]⟩

theorem posAt_mem {cl : Nat → Cls} {g : Fin 8} {col : List Sh} {y j : Nat}
    (h : col[j]? = some .m) : (cl (y + j), sqN g (y + j)) ∈ posAt cl g y col := by
  induction col generalizing y j with
  | nil => simp at h
  | cons a col ih =>
    simp only [posAt, List.mem_append]
    cases j with
    | zero => left; simp at h; simp [h]
    | succ j =>
      right
      have := ih (y := y + 1) (by simpa using h)
      rwa [show y + 1 + j = y + (j + 1) by omega] at this

def isO (q : Cls) : Bool := q = .O
def isG (q : Cls) : Bool := q = .G

theorem bool_split (a b : Bool) (h : b = true → a = true) :
    (a && !b).toNat + b.toNat = a.toNat := by
  cases a <;> cases b <;> simp at h ⊢

theorem side_counts (c : Color) (r f : Nat) (δ : Bool) (hr : r < 8) (R : List (List Sh))
    (h7 : R.length ≤ 7) (hok : okSide c r R) :
    (posS c r f δ R).countP (fun p => isO p.1) + (run c r R).1.h.toNat ≤ 1 ∧
    (posS c r f δ R).countP (fun p => isG p.1) + ((run c r R).1.u.toNat + (run c r R).1.d.toNat)
      ≤ 2 ∧
    (posS c r f δ R).countP isH ≤ knT r R.length := by
  induction R with
  | nil =>
    refine ⟨by simp [posS, run, start], ?_, by simp [posS]⟩
    simp only [posS, run, List.countP_nil]
    generalize start r = s
    cases s.u <;> cases s.d <;> decide
  | cons col R ih =>
    simp only [List.length_cons] at h7
    obtain ⟨hl, hc, h2⟩ := hok
    obtain ⟨i1, i2, i3⟩ := ih (by omega) h2
    have hv := run_valid c r hr R
    simp only [posS, run, List.countP_append, List.length_cons, knT]
    generalize (run c r R).1 = s at *
    generalize hi : R.length + 1 = i at *
    generalize gAt f δ i = g
    have key : ∀ (q : Cls → Bool) (w : Nat → Nat),
        (∀ j a, col[j]? = some a → a = .m → q (cls r i s j) = true → 1 ≤ w j) →
        (posAt (cls r i s) g 0 col).countP (fun p => q p.1) ≤ S (List.range 8) w := by
      intro q w h
      have := posAt_countP_le (cls r i s) g q w col 0 (by simpa using h)
      rwa [sAt_eq, hl, ← List.range_eq_range'] at this
    have single : ∀ (z : Nat) (b : Bool), S (List.range 8) (fun y => if y = z ∧ b = true then 1 else 0)
        ≤ b.toNat := by
      intro z b
      cases b
      · simp [S_zero]
      · have := S_ite_eq (List.range 8) List.nodup_range z (fun _ => 1)
        simp only [and_true, Bool.toNat_true]
        have e : (fun y => if y = z then 1 else 0) = fun y => if z = y then 1 else 0 := by
          funext y; simp only [eq_comm]
        rw [e, this]; split <;> omega
    simp only [St.valid, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_true_eq] at hv
    have hnotE : ∀ {j}, col[j]? = some .m → emptyAt col j = false := by
      intro j hj; rw [emptyAt_eq hj]; rfl
    refine ⟨?_, ?_, ?_⟩
    · have h1 := key isO (fun y => if y = r ∧ (s.h && !(next r i s col).h) = true then 1 else 0) (by
        intro j a hj ha hq
        subst ha
        have hj2 : s.h = true ∧ j = r := by
          simp only [isO, cls] at hq
          split at hq
          · cases hq
          · split at hq
            · rename_i h; simpa using h
            · split at hq
              · cases hq
              · split at hq <;> cases hq
        obtain ⟨h1, rfl⟩ := hj2
        have : (next j i s col).h = false := by simp [next, hnotE hj]
        simp [h1, this])
      have h2 := single r (s.h && !(next r i s col).h)
      have h3 : (next r i s col).h = true → s.h = true := by
        simp only [next, Bool.and_eq_true]; exact fun h => h.1
      have h4 := bool_split _ _ h3
      omega
    · have h1 := key isG (fun y => (if y = r + i ∧ (s.u && !(next r i s col).u) = true then 1 else 0) +
          (if y = r - i ∧ (s.d && !(next r i s col).d) = true then 1 else 0)) (by
        intro j a hj ha hq
        subst ha
        have hj2 : (s.u = true ∧ j = r + i) ∨ (s.d = true ∧ j + i = r) := by
          simp only [isG, cls] at hq
          split at hq
          · rename_i h; left; simpa using h
          · split at hq
            · cases hq
            · split at hq
              · rename_i h; right; simpa using h
              · split at hq <;> cases hq
        rcases hj2 with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
        · have : (next r i s col).u = false := by simp [next, hnotE hj]
          simp [h1, this]
        · have : (next (j + i) i s col).d = false := by simp [next, hnotE hj]
          simp [h1, this])
      rw [S_add] at h1
      have h2 := single (r + i) (s.u && !(next r i s col).u)
      have h2' := single (r - i) (s.d && !(next r i s col).d)
      have h3 : (next r i s col).u = true → s.u = true := by
        simp only [next, Bool.and_eq_true]; exact fun h => h.1.1
      have h4 : (next r i s col).d = true → s.d = true := by
        simp only [next, Bool.and_eq_true]; exact fun h => h.1.1
      have h5 := bool_split _ _ h3
      have h6 := bool_split _ _ h4
      omega
    · have h1 := key (fun q => decide (q = .H)) (fun y => (kn r i y).toNat) (by
        intro j a hj ha hq
        simp only [cls] at hq
        split at hq
        · cases hq
        · split at hq
          · cases hq
          · split at hq
            · cases hq
            · split at hq
              · rename_i h; simp [h]
              · cases hq)
      have e : (fun p : Cls × Sq => decide (p.1 = .H)) = isH := rfl
      rw [e] at h1
      omega

theorem king_counts (r : Nat) (hr : r < 8) (g : Fin 8) (col : List Sh) (hl : col.length = 8) :
    (posK r g col).countP (fun p => isO p.1) ≤ 2 ∧
    (posK r g col).countP (fun p => isG p.1) = 0 ∧ (posK r g col).countP isH = 0 := by
  unfold posK
  refine ⟨?_, ?_, ?_⟩
  · have := posAt_countP_le (clK r (dnD r col) (upD r col)) g isO
      (fun y => if (y < r ∧ r - y = dnD r col) ∨ (r < y ∧ y - r = upD r col) then 1 else 0) col 0 (by
        intro j a _ _ hq
        rw [Nat.zero_add] at hq ⊢
        simp only [isO, clK] at hq
        split at hq
        · rename_i h; simp [h]
        · cases hq)
    rw [sAt_eq, hl, ← List.range_eq_range'] at this
    refine Nat.le_trans this ?_
    obtain ⟨d, hd, hd1, _⟩ := dn_spec r col
    obtain ⟨u, hu, hu1, _⟩ := up_spec r hr col
    rw [hd, hu]
    have h : ∀ r < 8, ∀ d < 8, ∀ u < 8, S (List.range 8) (fun y =>
        if (y < r ∧ r - y = d + 1) ∨ (r < y ∧ y - r = u + 1) then 1 else 0) ≤ 2 := by
      decide +kernel
    exact h r hr d (by omega) u (by omega)
  · rw [List.countP_eq_zero]
    intro p hp hq
    obtain ⟨j, _, rfl⟩ := mem_posAt hp
    simp only [isG, clK] at hq
    split at hq <;> cases hq
  · rw [List.countP_eq_zero]
    intro p hp hq
    obtain ⟨j, _, rfl⟩ := mem_posAt hp
    simp only [isH, clK] at hq
    split at hq <;> cases hq

/-! ## Files of a board -/

def colB (c : Color) (b : Board) (g : Fin 8) : List Sh :=
  (List.finRange 8).map fun y => shOf c (b (sq g y))

theorem colB_length (c : Color) (b : Board) (g : Fin 8) : (colB c b g).length = 8 := by
  simp [colB]

theorem sq_eq_sqN (g y : Fin 8) : sq g y = sqN g y.val := by
  simp only [sq, sqN]; congr 1; omega

theorem colB_get (c : Color) (b : Board) (g : Fin 8) (y : Nat) (hy : y < 8) :
    (colB c b g)[y]? = some (shOf c (b (sqN g y))) := by
  rw [← sq_eq_sqN g ⟨y, hy⟩]
  simp [colB, hy]

theorem colB_get' {c : Color} {b : Board} {g : Fin 8} {y : Nat} {a : Sh}
    (h : (colB c b g)[y]? = some a) : y < 8 ∧ a = shOf c (b (sqN g y)) := by
  have hy : y < 8 := by
    rw [← colB_length c b g]; exact (List.getElem?_eq_some_iff.1 h).1
  rw [colB_get c b g y hy] at h
  exact ⟨hy, (Option.some.inj h).symm⟩

/-- Files of one side, from the farthest (distance `n`) to the nearest. -/
def sideB (c : Color) (b : Board) (f : Nat) (δ : Bool) : Nat → List (List Sh)
  | 0 => []
  | n + 1 => colB c b (gAt f δ (n + 1)) :: sideB c b f δ n

theorem sideB_length (c : Color) (b : Board) (f : Nat) (δ : Bool) (n : Nat) :
    (sideB c b f δ n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sideB, ih]

/-- Number of files on a side. -/
def nSide (f : Nat) (δ : Bool) : Nat := if δ then 7 - f else f

theorem shOf_e {c : Color} {v : Option Piece} (h : shOf c v = .e) : v = none := by
  rcases v with _ | ⟨d, k⟩
  · rfl
  · cases d <;> cases k <;> cases c <;> simp [shOf] at h

theorem emptyB {c : Color} {b : Board} {g : Fin 8} {y : Nat} (hy : y < 8)
    (h : emptyAt (colB c b g) y = true) : b (sqN g y) = none := by
  rw [emptyAt_eq (colB_get c b g y hy)] at h
  exact shOf_e (of_decide_eq_true h)

/-- What an open ray means on the board. -/
theorem run_open (c : Color) (b : Board) (r f : Nat) (δ : Bool) (hr : r < 8) (n : Nat) :
    let s := (run c r (sideB c b f δ n)).1
    (s.u = true → r + n + 1 ≤ 7 ∧
      ∀ j, 1 ≤ j → j ≤ n → b (sqN (gAt f δ j) (r + j)) = none) ∧
    (s.h = true → ∀ j, 1 ≤ j → j ≤ n → b (sqN (gAt f δ j) r) = none) ∧
    (s.d = true → n + 1 ≤ r ∧ ∀ j, 1 ≤ j → j ≤ n → b (sqN (gAt f δ j) (r - j)) = none) := by
  induction n with
  | zero =>
    simp only [sideB, run, start, decide_eq_true_eq]
    refine ⟨fun h => ⟨by omega, fun j _ _ => by omega⟩, fun _ j _ _ => by omega,
      fun h => ⟨by omega, fun j _ _ => by omega⟩⟩
  | succ n ih =>
    simp only at ih ⊢
    obtain ⟨i1, i2, i3⟩ := ih
    simp only [sideB, run, sideB_length, next, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨by omega, fun j hj1 hj2 => ?_⟩
      by_cases hj : j = n + 1
      · subst hj; exact emptyB (by omega) h3
      · exact (i1 h1).2 j hj1 (by omega)
    · rintro ⟨h1, h3⟩ j hj1 hj2
      by_cases hj : j = n + 1
      · subst hj; exact emptyB hr h3
      · exact i2 h1 j hj1 (by omega)
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨by omega, fun j hj1 hj2 => ?_⟩
      by_cases hj : j = n + 1
      · subst hj; exact emptyB (by omega) h3
      · exact (i3 h1).2 j hj1 (by omega)

/-! ## Compatibility with a safe king -/

theorem king_unique {b : Board} {c : Color} (h : num b c .king = 1) {s t : Sq}
    (hs : b s = some ⟨c, .king⟩) (ht : b t = some ⟨c, .king⟩) : s = t := by
  unfold num Chess.cnt at h
  rw [List.countP_eq_length_filter] at h
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.1 h
  have h1 : ∀ u, b u = some ⟨c, .king⟩ → u = a := by
    intro u hu
    have : u ∈ allSq.filter fun s => b s == some ⟨c, .king⟩ := by
      rw [List.mem_filter]; exact ⟨by simp [allSq], by simp [hu]⟩
    rw [ha] at this
    exact List.mem_singleton.1 this
  rw [h1 s hs, h1 t ht]

theorem sqN_inj {g g' : Fin 8} {y y' : Nat} (hy : y < 8) (hy' : y' < 8)
    (h : sqN g y = sqN g' y') : g = g' ∧ y = y' := by
  have := congrArg Fin.val h
  simp only [sqN] at this
  constructor
  · apply Fin.ext; omega
  · omega

/-- A board with the king of color `c` on file `f`, rank `r`, not attacked. -/
structure KB (b : Board) (c : Color) (f r : Fin 8) : Prop where
  inv : BoardInv b
  king : b (sqN f r.val) = some ⟨c, .king⟩
  un : Unatt b c (sqN f r.val)

theorem numK {b : Board} (h : BoardInv b) (c : Color) : num b c .king = 1 := by
  cases c
  · exact h.whiteKing
  · exact h.blackKing

theorem shift_sqN (f r g : Fin 8) (y : Nat) (hy : y < 8) (d : Int × Int)
    (h1 : (f.val : Int) + d.1 = g.val) (h2 : (r.val : Int) + d.2 = y) :
    shift (sqN f r.val) d = some (sqN g y) := by
  rw [← sq_eq_sqN, ← sq_eq_sqN g ⟨y, hy⟩]
  exact shift_sq f r g ⟨y, hy⟩ d h1 h2

theorem shOf_w {c : Color} {v : Option Piece} (h : shOf c v = .w) : v = some ⟨.white, .pawn⟩ := by
  rcases v with _ | ⟨d, k⟩
  · cases h
  · cases d <;> cases k <;> cases c <;> simp [shOf] at h ⊢
theorem shOf_b {c : Color} {v : Option Piece} (h : shOf c v = .b) : v = some ⟨.black, .pawn⟩ := by
  rcases v with _ | ⟨d, k⟩
  · cases h
  · cases d <;> cases k <;> cases c <;> simp [shOf] at h ⊢
theorem shOf_o {c : Color} {v : Option Piece} (h : shOf c v = .o) : v = some ⟨c, .king⟩ := by
  rcases v with _ | ⟨d, k⟩
  · cases h
  · cases d <;> cases k <;> cases c <;> simp [shOf] at h ⊢
theorem shOf_x {c : Color} {v : Option Piece} (h : shOf c v = .x) : v = some ⟨c.opp, .king⟩ := by
  rcases v with _ | ⟨d, k⟩
  · cases h
  · cases d <;> cases k <;> cases c <;> simp [shOf, Color.opp] at h ⊢

theorem pawn_rank {b : Board} (h : BoardInv b) {c : Color} {g : Fin 8} {y : Nat} (hy : y < 8)
    (hb : b (sqN g y) = some ⟨c, .pawn⟩) : 1 ≤ y ∧ y ≤ 6 := by
  have := h.pawnRanks _ c hb
  simp only [rank, sqN] at this
  omega

def sg (δ : Bool) : Int := if δ then 1 else -1

theorem gAt_val {f : Fin 8} {δ : Bool} {i : Nat} (h : i ≤ nSide f.val δ) :
    ((gAt f.val δ i).val : Int) = f.val + sg δ * i := by
  unfold gAt nSide sg at *
  cases δ <;> simp only [Bool.false_eq_true, ite_true, ite_false] at * <;> omega

theorem okSide_board {b : Board} {c : Color} {f r : Fin 8} (h : KB b c f r) (δ : Bool) (n : Nat)
    (hn : n ≤ nSide f.val δ) : okSide c r.val (sideB c b f.val δ n) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine ⟨colB_length _ _ _, ?_, ih (by omega)⟩
    rw [sideB_length]
    intro y a hya
    obtain ⟨hy, ha⟩ := colB_get' hya
    have hg := gAt_val hn
    cases a with
    | e => rfl
    | m => rfl
    | o =>
      exfalso
      have h1 := king_unique (numK h.inv c) (shOf_o ha.symm) h.king
      have := (sqN_inj hy r.isLt h1).1
      have h2 : ((gAt f.val δ (n + 1)).val : Int) = f.val := by rw [this]
      rw [h2] at hg
      unfold sg at hg; cases δ <;> simp at hg <;> omega
    | w =>
      have hb := shOf_w ha.symm
      have h1 := pawn_rank h.inv hy hb
      simp only [okS, Bool.and_eq_true, decide_eq_true_eq, h1, Bool.not_eq_true', true_and]
      cases hc : ((n + 1 == 1 && pE c == .w) && atk c r.val y) with
      | false => rfl
      | true =>
        exfalso
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨⟨h2, h3⟩, h4⟩ := hc
        cases c with
        | white => simp [pE] at h3
        | black =>
          simp only [atk, beq_iff_eq] at h4
          refine h.un.pawn (sg δ) (by unfold sg; cases δ <;> simp) _
            (shift_sqN f r _ y hy _ ?_ ?_) hb
          · rw [hg, h2]; simp
          · simp only [Color.opp, fwd]; omega
    | b =>
      have hb := shOf_b ha.symm
      have h1 := pawn_rank h.inv hy hb
      simp only [okS, Bool.and_eq_true, decide_eq_true_eq, h1, Bool.not_eq_true', true_and]
      cases hc : ((n + 1 == 1 && pE c == .b) && atk c r.val y) with
      | false => rfl
      | true =>
        exfalso
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨⟨h2, h3⟩, h4⟩ := hc
        cases c with
        | black => simp [pE] at h3
        | white =>
          simp only [atk, beq_iff_eq] at h4
          refine h.un.pawn (sg δ) (by unfold sg; cases δ <;> simp) _
            (shift_sqN f r _ y hy _ ?_ ?_) hb
          · rw [hg, h2]; simp
          · simp only [Color.opp, fwd]; omega
    | x =>
      have hb := shOf_x ha.symm
      simp only [okS, Bool.not_eq_true']
      cases hc : ((n + 1 == 1 && decide (y ≤ r.val + 1)) && decide (r.val ≤ y + 1)) with
      | false => rfl
      | true =>
        exfalso
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
        obtain ⟨⟨h2, h3⟩, h4⟩ := hc
        refine h.un.king (sg δ, (y : Int) - r.val) ?_ _ (shift_sqN f r _ y hy _ ?_ ?_) hb
        · have : (y : Int) - r.val = 0 ∨ (y : Int) - r.val = 1 ∨ (y : Int) - r.val = -1 := by omega
          rcases this with h | h | h <;> rw [h] <;> cases δ <;> simp [sg, kingDirs, rookDirs, bishopDirs]
        · rw [hg, h2]; simp
        · simp only; omega

theorem okKing_board {b : Board} {c : Color} {f r : Fin 8} (h : KB b c f r) :
    okKing r.val (colB c b f) := by
  refine ⟨colB_length _ _ _, ?_⟩
  intro y a hya
  obtain ⟨hy, ha⟩ := colB_get' hya
  by_cases hyr : y = r.val
  · subst hyr
    rw [ite_eq_left rfl, ha, h.king]
    cases c <;> simp [shOf]
  · rw [ite_eq_right hyr]
    cases a with
    | e => rfl
    | m => rfl
    | o =>
      exact (hyr (sqN_inj hy r.isLt (king_unique (numK h.inv c) (shOf_o ha.symm) h.king)).2).elim
    | w => have := pawn_rank h.inv hy (shOf_w ha.symm); simp [okK, this]
    | b => have := pawn_rank h.inv hy (shOf_b ha.symm); simp [okK, this]
    | x =>
      have hb := shOf_x ha.symm
      simp only [okK, Bool.not_eq_true']
      cases hc : (decide (y ≤ r.val + 1) && decide (r.val ≤ y + 1)) with
      | false => rfl
      | true =>
        exfalso
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        refine h.un.king (0, (y : Int) - r.val) ?_ _ (shift_sqN f r f y hy _ ?_ ?_) hb
        · have : (y : Int) - r.val = 1 ∨ (y : Int) - r.val = -1 := by omega
          rcases this with h | h <;> rw [h] <;> simp [kingDirs, rookDirs, bishopDirs]
        · simp
        · simp only; omega

end Chess.Count
