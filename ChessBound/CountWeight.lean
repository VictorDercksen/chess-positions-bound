import ChessBound.CountShape
/-!
# Weights in terms of the classes of the men
-/

namespace Chess.Count

/-- Square on file `g`, rank `y`. -/
def sqN (g : Fin 8) (y : Nat) : Sq := ⟨8 * (y % 8) + g.val, by omega⟩

/-- Positions of the men of a file (read from rank `y` on), with their classes. -/
def posAt (cl : Nat → Cls) (g : Fin 8) : Nat → List Sh → List (Cls × Sq)
  | _, [] => []
  | y, a :: col => (if a = .m then [(cl y, sqN g y)] else []) ++ posAt cl g (y + 1) col

/-- Product of cell weights from rank `y` on. -/
def wAt (f : Nat → Sh → Nat) : Nat → List Sh → Nat
  | _, [] => 1
  | y, a :: col => f y a * wAt f (y + 1) col

def sAt (f : Nat → Nat) : Nat → List Sh → Nat
  | _, [] => 0
  | y, _ :: col => f y + sAt f (y + 1) col

theorem wprod_eq (f : Nat → Sh → Nat) (col : List Sh) (y : Nat) :
    wprod ((List.range' y col.length).map f) col = wAt f y col := by
  induction col generalizing y with
  | nil => rfl
  | cons a col ih => simp only [List.length_cons, List.range'_succ, List.map_cons, wprod, wAt, ih]

theorem wprod_range (f : Nat → Sh → Nat) (col : List Sh) (h : col.length = 8) :
    wprod ((List.range 8).map f) col = wAt f 0 col := by
  rw [← wprod_eq, h, List.range_eq_range']

theorem sAt_eq (f : Nat → Nat) (col : List Sh) (y : Nat) :
    sAt f y col = S (List.range' y col.length) f := by
  induction col generalizing y with
  | nil => rfl
  | cons a col ih => simp only [List.length_cons, List.range'_succ, S_cons, sAt, ih]

def isJ (p : Cls × Sq) : Bool := p.1 = .O || p.1 = .G
def isH (p : Cls × Sq) : Bool := p.1 = .H

/-- Exchange of the common factors cell by cell. -/
theorem wAt_rel (f : Nat → Sh → Nat) (cl : Nat → Cls) (g : Fin 8) (q k : Nat → Nat)
    (col : List Sh) (y : Nat)
    (h : ∀ j a, col[j]? = some a →
      f (y + j) a * (4 ^ (if a = .m ∧ (cl (y + j) = .O ∨ cl (y + j) = .G) then 1 else 0) *
        8 ^ (if a = .m ∧ cl (y + j) = .H then 1 else 0)) =
      3 ^ (if a = .m ∧ (cl (y + j) = .O ∨ cl (y + j) = .G) then 1 else 0) *
        7 ^ (if a = .m ∧ cl (y + j) = .H then 1 else 0) * (4 ^ q (y + j) * 8 ^ k (y + j))) :
    wAt f y col * (4 ^ (posAt cl g y col).countP isJ * 8 ^ (posAt cl g y col).countP isH) =
      3 ^ (posAt cl g y col).countP isJ * 7 ^ (posAt cl g y col).countP isH *
        (4 ^ sAt q y col * 8 ^ sAt k y col) := by
  induction col generalizing y with
  | nil => simp [wAt, posAt, sAt]
  | cons a col ih =>
    have h0 := h 0 a rfl
    rw [Nat.add_zero] at h0
    have h1 := ih (y + 1) (fun j a' hj => by
      have := h (j + 1) a' (by simpa using hj)
      rwa [show y + (j + 1) = y + 1 + j by omega] at this)
    have e1 : (posAt cl g y (a :: col)).countP isJ =
        (if a = .m ∧ (cl y = .O ∨ cl y = .G) then 1 else 0) +
          (posAt cl g (y + 1) col).countP isJ := by
      simp only [posAt, List.countP_append]; congr 1
      by_cases ha : a = .m <;> simp [ha, isJ]
    have e2 : (posAt cl g y (a :: col)).countP isH =
        (if a = .m ∧ cl y = .H then 1 else 0) + (posAt cl g (y + 1) col).countP isH := by
      simp only [posAt, List.countP_append]; congr 1
      by_cases ha : a = .m <;> simp [ha, isH]
    rw [e1, e2]
    simp only [wAt, sAt, Nat.pow_add]
    have := congr (congrArg (· * ·) h0) h1
    calc _ = _ := by ac_rfl
      _ = _ := this
      _ = _ := by ac_rfl

/-! ## Side files -/

/-- Number of rays closed at rank `y`. -/
def qT (r i : Nat) (s s' : St) (y : Nat) : Nat :=
  if s.u && y == r + i then (!s'.u).toNat
  else if s.h && y == r then (!s'.h).toNat
  else if s.d && y + i == r then (!s'.d).toNat
  else 0

def St.valid (r i : Nat) (s : St) : Bool := (!s.u || decide (r + i ≤ 7)) && (!s.d || decide (i ≤ r))
def St.sub (s' s : St) : Bool := (!s'.u || s.u) && (!s'.h || s.h) && (!s'.d || s.d)

theorem qT_sum (r i : Nat) (hr : r < 8) (h1 : 1 ≤ i) (h7 : i ≤ 7) (s s' : St)
    (hv : s.valid r i = true) (hs : s'.sub s = true) :
    S (List.range 8) (qT r i s s') + opn s' = opn s := by
  have h : (List.range 8).all (fun r => (List.range 8).all fun i => sts.all fun s => sts.all fun s' =>
      !(Nat.ble 1 i && s.valid r i && s'.sub s) ||
        Nat.beq (S (List.range 8) (qT r i s s') + opn s') (opn s)) = true := by decide +kernel
  simp only [List.all_eq_true, List.mem_range] at h
  have := h r hr i (by omega) s (mem_sts s) s' (mem_sts s')
  have h1' : Nat.ble 1 i = true := Nat.ble_eq_true_of_le h1
  rw [h1', hv, hs] at this
  exact Nat.eq_of_beq_eq_true (by simpa using this)

theorem emptyAt_eq {col : List Sh} {y : Nat} {a : Sh} (h : col[y]? = some a) :
    emptyAt col y = decide (a = .e) := by
  unfold emptyAt; rw [List.getD_eq_getElem?_getD, h]; rfl

theorem next_sub (r i : Nat) (s : St) (col : List Sh) : (next r i s col).sub s = true := by
  obtain ⟨u, h, d⟩ := s
  cases u <;> cases h <;> cases d <;> simp [St.sub, next]

theorem next_valid (r i : Nat) (s : St) (col : List Sh) : (next r i s col).valid r (i + 1) = true := by
  simp only [St.valid, next, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  constructor
  · by_cases h : r + i + 1 ≤ 7
    · right; omega
    · left; simp [h]
  · by_cases h : i + 1 ≤ r
    · right; omega
    · left; simp [h]

theorem col_rel (c : Color) (r i : Nat) (g : Fin 8) (hr : r < 8) (h1 : 1 ≤ i) (h7 : i ≤ 7)
    (s : St) (hv : s.valid r i = true) (col : List Sh) (hl : col.length = 8)
    (hok : ∀ y a, col[y]? = some a → okS c r i y a = true) :
    let s' := next r i s col
    let p := posAt (cls r i s) g 0 col
    wprod (wsS c r i s s') col * (4 ^ p.countP isJ * 8 ^ p.countP isH) * 4 ^ opn s' =
      3 ^ p.countP isJ * 7 ^ p.countP isH *
        (4 ^ opn s * 8 ^ S (List.range 8) fun y => (kn r i y).toNat) := by
  intro s' p
  have hw : wprod (wsS c r i s s') col = wAt (cellW c r i s s') 0 col := wprod_range _ _ hl
  have hrel := wAt_rel (cellW c r i s s') (cls r i s) g (qT r i s s') (fun y => (kn r i y).toNat)
    col 0 (by
      intro y a ha
      rw [Nat.zero_add]
      have hk := hok y a ha
      have hy : y < 8 := by
        rw [← hl]; exact (List.getElem?_eq_some_iff.1 ha).1
      simp only [St.valid, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        decide_eq_true_eq] at hv
      unfold cellW cls qT
      rw [hk]
      simp only [ite_true]
      by_cases c1 : (s.u && y == r + i) = true
      · have hu : s.u = true := by simp at c1; exact c1.1
        have hy : y = r + i := by simp at c1; exact c1.2
        have hkn : kn r i y = false := by
          simp only [kn, Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne]; omega
        have hs' : s'.u = (decide (r + i + 1 ≤ 7) && decide (a = .e)) := by
          simp only [s', next, hu, Bool.true_and]; rw [emptyAt_eq (hy ▸ ha)]
        rw [ite_eq_left c1, ite_eq_left c1, ite_eq_left c1, hs', hkn]
        cases a <;> by_cases hc : r + i + 1 ≤ 7 <;> simp [rw', hc]
      · rw [ite_eq_right c1, ite_eq_right c1, ite_eq_right c1]
        by_cases c2 : (s.h && y == r) = true
        · have hu : s.h = true := by simp at c2; exact c2.1
          have hy : y = r := by simp at c2; exact c2.2
          have hkn : kn r i y = false := by
            simp only [kn, Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne]; omega
          have hs' : s'.h = decide (a = .e) := by
            simp only [s', next, hu, Bool.true_and]; rw [emptyAt_eq (hy ▸ ha)]
          rw [ite_eq_left c2, ite_eq_left c2, ite_eq_left c2, hs', hkn]
          cases a <;> simp [rw']
        · rw [ite_eq_right c2, ite_eq_right c2, ite_eq_right c2]
          by_cases c3 : (s.d && y + i == r) = true
          · have hu : s.d = true := by simp at c3; exact c3.1
            have hy : y + i = r := by simp at c3; exact c3.2
            have hkn : kn r i y = false := by
              simp only [kn, Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne]; omega
            have hs' : s'.d = (decide (i + 1 ≤ r) && decide (a = .e)) := by
              simp only [s', next, hu, Bool.true_and]
              rw [emptyAt_eq (show col[r - i]? = some a by rw [← ha]; congr 1; omega)]
            rw [ite_eq_left c3, ite_eq_left c3, ite_eq_left c3, hs', hkn]
            cases a <;> by_cases hc : i + 1 ≤ r <;> simp [rw', hc]
          · rw [ite_eq_right c3, ite_eq_right c3, ite_eq_right c3]
            cases hkn : kn r i y <;> cases a <;> simp)
  rw [sAt_eq, sAt_eq, hl, ← List.range_eq_range'] at hrel
  have hq := qT_sum r i hr h1 h7 s s' hv (next_sub r i s col)
  rw [hw, hrel, ← hq, Nat.pow_add]
  ac_rfl

/-- Positions of the men on a side with their classes; `δ` is the direction. -/
def gAt (f : Nat) (δ : Bool) (i : Nat) : Fin 8 :=
  ⟨(if δ then f + i else f - i) % 8, Nat.mod_lt _ (by decide)⟩

def posS (c : Color) (r f : Nat) (δ : Bool) : List (List Sh) → List (Cls × Sq)
  | [] => []
  | col :: R => posAt (cls r (R.length + 1) (run c r R).1) (gAt f δ (R.length + 1)) 0 col ++
      posS c r f δ R

/-- All files of a side have eight cells compatible with a safe king. -/
def okSide (c : Color) (r : Nat) : List (List Sh) → Prop
  | [] => True
  | col :: R => col.length = 8 ∧ (∀ y a, col[y]? = some a → okS c r (R.length + 1) y a = true) ∧
      okSide c r R

theorem start_valid (r : Nat) (hr : r < 8) : (start r).valid r 1 = true := by
  simp only [St.valid, start, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not]
  omega

theorem run_valid (c : Color) (r : Nat) (hr : r < 8) (R : List (List Sh)) :
    (run c r R).1.valid r (R.length + 1) = true := by
  cases R with
  | nil => exact start_valid r hr
  | cons col R => exact next_valid _ _ _ _

theorem run_rel (c : Color) (r f : Nat) (δ : Bool) (hr : r < 8) (R : List (List Sh))
    (h7 : R.length ≤ 7) (hok : okSide c r R) :
    (run c r R).2 * (4 ^ (posS c r f δ R).countP isJ * 8 ^ (posS c r f δ R).countP isH) *
      4 ^ opn (run c r R).1 =
    3 ^ (posS c r f δ R).countP isJ * 7 ^ (posS c r f δ R).countP isH *
      (4 ^ opn (start r) * 8 ^ knT r R.length) := by
  induction R with
  | nil => simp [run, posS, knT]
  | cons col R ih =>
    simp only [List.length_cons] at h7
    obtain ⟨hl, h1, h2⟩ := hok
    have e1 := ih (by omega) h2
    have e2 := col_rel c r (R.length + 1) (gAt f δ (R.length + 1)) hr (by omega) (by omega)
      (run c r R).1 (run_valid c r hr R) col hl h1
    simp only at e2
    simp only [run, posS, List.countP_append, Nat.pow_add, List.length_cons, knT]
    generalize next r (R.length + 1) (run c r R).1 col = s' at *
    generalize wprod (wsS c r (R.length + 1) (run c r R).1 s') col = W at *
    generalize (posAt (cls r (R.length + 1) (run c r R).1) (gAt f δ (R.length + 1)) 0 col) = p at *
    generalize posS c r f δ R = q at *
    have := congr (congrArg (· * ·) e1) e2
    have hp : 0 < 4 ^ opn (run c r R).1 := Nat.pow_pos (by decide)
    apply Nat.eq_of_mul_eq_mul_right hp
    calc _ = _ := by ac_rfl
      _ = _ := this
      _ = _ := by ac_rfl

theorem knT_le (r n : Nat) (hr : r < 8) (hn : n < 8) : knT r n ≤ 4 := by
  have : ∀ r < 8, ∀ n < 8, knT r n ≤ 4 := by decide +kernel
  exact this r hr n hn

theorem opn_le (s : St) : opn s ≤ 3 := by
  obtain ⟨u, h, d⟩ := s; cases u <;> cases h <;> cases d <;> decide

/-- Weight of a side in terms of its classes. -/
theorem side_rel (c : Color) (r f : Nat) (δ : Bool) (hr : r < 8) (R : List (List Sh))
    (h7 : R.length ≤ 7) (hok : okSide c r R) :
    (run c r R).2 * endW r R.length (run c r R).1 *
      (4 ^ (posS c r f δ R).countP isJ * 8 ^ (posS c r f δ R).countP isH) =
    3 ^ (posS c r f δ R).countP isJ * 7 ^ (posS c r f δ R).countP isH * 2 ^ 18 := by
  cases R with
  | nil => simp [run, posS, endW]
  | cons col R =>
    have h := run_rel c r f δ hr (col :: R) h7 hok
    have h1 := knT_le r (col :: R).length hr (by omega)
    have h2 := opn_le (start r)
    generalize col :: R = R' at *
    unfold endW
    by_cases h0 : R'.length = 0
    · have : R' = [] := List.eq_nil_of_length_eq_zero h0
      subst this; simp [run, posS]
    · rw [ite_eq_right h0]
      have e : 4 ^ opn (start r) * 8 ^ knT r R'.length *
          (4 ^ (3 - opn (start r)) * 8 ^ (4 - knT r R'.length)) = 2 ^ 18 := by
        have a1 : 4 ^ opn (start r) * 4 ^ (3 - opn (start r)) = 4 ^ 3 := by
          rw [← Nat.pow_add]; congr 1; omega
        have a2 : 8 ^ knT r R'.length * 8 ^ (4 - knT r R'.length) = 8 ^ 4 := by
          rw [← Nat.pow_add]; congr 1; omega
        calc _ = (4 ^ opn (start r) * 4 ^ (3 - opn (start r))) *
            (8 ^ knT r R'.length * 8 ^ (4 - knT r R'.length)) := by ac_rfl
          _ = 2 ^ 18 := by rw [a1, a2]
      rw [← e]
      calc _ = ((run c r R').2 * (4 ^ (posS c r f δ R').countP isJ *
            8 ^ (posS c r f δ R').countP isH) * 4 ^ opn (run c r R').1) *
            (4 ^ (3 - opn (start r)) * 8 ^ (4 - knT r R'.length)) := by ac_rfl
        _ = _ := by rw [h]; ac_rfl

/-! ## The king's file -/

/-- Classes on the king's file. -/
def clK (r d u y : Nat) : Cls :=
  if (y < r ∧ r - y = d) ∨ (r < y ∧ y - r = u) then .O else .F

def posK (r : Nat) (g : Fin 8) (col : List Sh) : List (Cls × Sq) :=
  posAt (clK r (dnD r col) (upD r col)) g 0 col

def okKing (r : Nat) (col : List Sh) : Prop :=
  col.length = 8 ∧ ∀ y a, col[y]? = some a → if y = r then a = .o else okK r y a = true

theorem king_rel (r : Nat) (hr : r < 8) (g : Fin 8) (col : List Sh) (h : okKing r col) :
    kingW1 r col * (4 ^ (posK r g col).countP isJ * 8 ^ (posK r g col).countP isH) =
      3 ^ (posK r g col).countP isJ * 7 ^ (posK r g col).countP isH * 2 ^ 4 := by
  obtain ⟨hl, h⟩ := h
  obtain ⟨d, hd, hd1, hd2, hd3⟩ := dn_spec r col
  obtain ⟨u, hu, hu1, hu2, hu3⟩ := up_spec r hr col
  unfold kingW1 posK
  rw [hd, hu]
  have hw : wprod (wsK r (d + 1) (u + 1)) col = wAt (kcW r (d + 1) (u + 1)) 0 col :=
    wprod_range _ _ hl
  let q : Nat → Nat := fun y => if (y < r ∧ r - y = d + 1) ∨ (r < y ∧ y - r = u + 1) then 1 else 0
  have hrel := wAt_rel (kcW r (d + 1) (u + 1)) (clK r (d + 1) (u + 1)) g q (fun _ => 0) col 0 (by
    intro y a ha
    rw [Nat.zero_add]
    have h0 := h y a ha
    have hy : y < 8 := by rw [← hl]; exact (List.getElem?_eq_some_iff.1 ha).1
    have hea := emptyAt_eq ha
    unfold kcW clK
    simp only [q]
    by_cases hyr : y = r
    · subst hyr
      simp only [ite_true] at h0
      subst h0
      simp
    · rw [ite_eq_right hyr] at h0
      rw [ite_eq_right hyr, h0]
      simp only [ite_true]
      by_cases hlt : y < r
      · simp only [hlt, ite_true, true_and]
        have hn : ¬ r < y := by omega
        simp only [hn, false_and, or_false]
        by_cases h1 : r - y < d + 1
        · have := hd3 (r - y - 1) (by omega)
          rw [show r - (r - y - 1 + 1) = y by omega, hea] at this
          have : a = .e := by simpa using this
          subst this
          simp [h1, Nat.ne_of_lt h1]
        · by_cases h2 : r - y = d + 1
          · have : emptyAt col (r - (d + 1)) = false := hd2.resolve_left (by omega)
            rw [show r - (d + 1) = y by omega, hea] at this
            have : a ≠ .e := by simpa using this
            cases a <;> simp [h2] at this ⊢
          · simp [h1, h2]
      · have hn : r < y := by omega
        simp only [hlt, hn, ite_false, false_and, true_and, false_or]
        by_cases h1 : y - r < u + 1
        · have := hu3 (y - r - 1) (by omega)
          rw [show r + (y - r - 1) + 1 = y by omega, hea] at this
          have : a = .e := by simpa using this
          subst this
          simp [h1, Nat.ne_of_lt h1]
        · by_cases h2 : y - r = u + 1
          · have : emptyAt col (r + u + 1) = false := hu2.resolve_left (by omega)
            rw [show r + u + 1 = y by omega, hea] at this
            have : a ≠ .e := by simpa using this
            cases a <;> simp [h2] at this ⊢
          · simp [h1, h2])
  rw [sAt_eq, sAt_eq, hl, ← List.range_eq_range', S_zero, Nat.pow_zero, Nat.mul_one] at hrel
  have hend : endK r (d + 1) (u + 1) * 4 ^ S (List.range 8) q = 2 ^ 4 := by
    have : ∀ r < 8, ∀ d < 8, d ≤ r → ∀ u < 8, u ≤ 7 - r → endK r (d + 1) (u + 1) *
        4 ^ S (List.range 8) (fun y =>
          if (y < r ∧ r - y = d + 1) ∨ (r < y ∧ y - r = u + 1) then 1 else 0) = 2 ^ 4 := by
      decide +kernel
    exact this r hr d (by omega) hd1 u (by omega) hu1
  rw [hw, Nat.mul_assoc, hrel, ← hend]
  ac_rfl

/-! ## The whole board -/

def posAll (c : Color) (r f : Nat) (g : Fin 8) (col : List Sh) (R L : List (List Sh)) :
    List (Cls × Sq) :=
  posK r g col ++ (posS c r f true R ++ posS c r f false L)

theorem all_rel (c : Color) (r f : Nat) (hr : r < 8) (g : Fin 8) (col : List Sh)
    (R L : List (List Sh)) (h1 : okKing r col) (h2 : R.length ≤ 7) (h3 : okSide c r R)
    (h4 : L.length ≤ 7) (h5 : okSide c r L) :
    let p := posAll c r f g col R L
    kingW1 r col * (((run c r R).2 * endW r R.length (run c r R).1) *
        ((run c r L).2 * endW r L.length (run c r L).1)) *
      (4 ^ p.countP isJ * 8 ^ p.countP isH) =
    3 ^ p.countP isJ * 7 ^ p.countP isH * 2 ^ 40 := by
  intro p
  have e1 := king_rel r hr g col h1
  have e2 := side_rel c r f true hr R h2 h3
  have e3 := side_rel c r f false hr L h4 h5
  simp only [p, posAll, List.countP_append, Nat.pow_add]
  have := congr (congrArg (· * ·) e1) (congr (congrArg (· * ·) e2) e3)
  calc _ = _ := by ac_rfl
    _ = _ := this
    _ = _ := by rw [show 2 ^ 40 = 2 ^ 4 * (2 ^ 18 * 2 ^ 18) from rfl]; ac_rfl

end Chess.Count
