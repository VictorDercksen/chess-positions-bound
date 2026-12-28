import ChessBound.CheckNear
import ChessBound.CheckPatTab
/-!
# Finite checks of the table of patterns

Everything here is evaluated by the kernel on the numbers in `patTab`. The statements about `pats` are in
`CheckPatFacts.lean`.
-/

namespace Chess.DC

/-! ## Squares as numbers, for fast evaluation -/

def dN (a b : Nat) : Nat := (a - b) + (b - a)

/-- `n` squares after `k` with the step `u - v`. -/
def walk (k u v : Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => (k + u - v) :: walk (k + u - v) u v n

/-- `betw` with numbers. -/
def btN (k x : Nat) : List Nat :=
  let a := dN (k % 8) (x % 8)
  let b := dN (k / 8) (x / 8)
  if Nat.beq a 0 || Nat.beq b 0 || Nat.beq a b then
    walk k ((if Nat.blt (k % 8) (x % 8) then 1 else 0) + (if Nat.blt (k / 8) (x / 8) then 8 else 0))
      ((if Nat.blt (x % 8) (k % 8) then 1 else 0) + (if Nat.blt (x / 8) (k / 8) then 8 else 0)) (max a b - 1)
  else []

def btOK (r : Fin 8) : Bool :=
  (List.finRange 8).all fun f => allSq.all fun x =>
    eqL ((betw ⟨8 * r.val + f.val, by omega⟩ x).map Fin.val) (btN (8 * r.val + f.val) x.val)

theorem bt0 : btOK 0 = true := by decide +kernel
theorem bt1 : btOK 1 = true := by decide +kernel
theorem bt2 : btOK 2 = true := by decide +kernel
theorem bt3 : btOK 3 = true := by decide +kernel
theorem bt4 : btOK 4 = true := by decide +kernel
theorem bt5 : btOK 5 = true := by decide +kernel
theorem bt6 : btOK 6 = true := by decide +kernel
theorem bt7 : btOK 7 = true := by decide +kernel

theorem row_sq (K : Sq) : (⟨8 * rank K + file K, by unfold file rank; omega⟩ : Sq) = K :=
  Fin.ext (by simp only; unfold file rank; omega)

theorem fin8 {P : Fin 8 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (h6 : P 6)
    (h7 : P 7) : ∀ r, P r
  | 0 => h0 | 1 => h1 | 2 => h2 | 3 => h3 | 4 => h4 | 5 => h5 | 6 => h6 | 7 => h7

theorem betw_val (K x : Sq) : (betw K x).map Fin.val = btN K.val x.val := by
  have h : ∀ r, btOK r = true := fin8 bt0 bt1 bt2 bt3 bt4 bt5 bt6 bt7
  have := List.all_eq_true.1 (List.all_eq_true.1 (h ⟨rank K, rank_lt K⟩) ⟨file K, file_lt K⟩
    (List.mem_finRange _)) x (mem_allSq x)
  simp only [row_sq] at this
  rw [eqL_spec this]
  congr 1
  unfold file rank; omega

theorem mem_btN {K x s : Sq} : s ∈ betw K x ↔ s.val ∈ btN K.val x.val := by
  rw [← betw_val, List.mem_map]
  exact ⟨fun h => ⟨s, h, rfl⟩, fun ⟨t, h, e⟩ => Fin.ext e ▸ h⟩

/-! ## The checks -/

/-- `s` is the source square of a last move that leads to a pattern of type `t`, king on `k`, moved man on `y`
(file `n % 8`, rank `n / 8`). For `ep` the captured pawn stood beside `s`, on the line of `y`. -/
def srcN (t : PTy) (k y s : Nat) : Bool :=
  let a := dN (s % 8) (y % 8)
  let b := dN (s / 8) (y / 8)
  match t with
  | .kO | .kD => Nat.beq (a * b) 2
  | .bO => Nat.beq a b && !Nat.beq a 0
  | .rD => (Nat.beq a 0 || Nat.beq b 0) && !Nat.beq (a + b) 0
  | .pO => Nat.beq (s + 16) k && Nat.beq (y / 8) (s / 8 + 1) && Nat.beq a 1
  | .prO | .prD => Nat.beq (s / 8) 6 && Nat.beq (y / 8) 7 && Nat.ble a 1
  | .ep => Nat.beq (s / 8) 4 && (btN k y).any fun u => Nat.beq (u / 8) 4 && Nat.beq (dN (s % 8) (u % 8)) 1

def nodupN : List Nat → Bool
  | [] => true
  | a :: l => l.all (fun b => !Nat.beq a b) && nodupN l

theorem nodupN_spec {l : List Nat} (h : nodupN l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a l ih =>
    unfold nodupN at h
    rw [Bool.and_eq_true, List.all_eq_true] at h
    refine List.nodup_cons.2 ⟨fun hm => ?_, ih h.2⟩
    have := h.1 a hm
    simp at this

/-- `f n`, but the kernel computes `n` first. -/
def force (n : Nat) (f : Nat → Bool) : Bool :=
  match n with
  | 0 => f 0
  | m + 1 => f (m + 1)

theorem force_eq (n : Nat) (f : Nat → Bool) : force n f = f n := by cases n <;> rfl

/-- King, `x`, `y` and the empty squares are different, and a source square exists. -/
def factN (t : PTy) (k x y : Nat) : Bool :=
  nodupN (k :: x :: y :: (btN k x ++ btN k y)) && (btN k x).any (srcN t k y)

/-- `x` and `y` stand on the lines that belong to the type. -/
def lineN (t : PTy) (k x y : Nat) : Bool :=
  let l (z : Nat) := Nat.beq (k % 8) (z % 8) || Nat.beq (k / 8) (z / 8)
  let g (z : Nat) := Nat.beq (dN (k % 8) (z % 8)) (dN (k / 8) (z / 8))
  let h (z : Nat) := Nat.beq (dN (k % 8) (z % 8) * dN (k / 8) (z / 8)) 2
  match t with
  | .kO => l x && h y
  | .kD => g x && h y
  | .bO | .ep => l x && g y
  | .rD => g x && l y
  | .pO => l x && Nat.beq (dN (k % 8) (y % 8)) 1 && Nat.beq (y / 8 + 1) (k / 8) && Nat.ble 1 (y / 8) &&
      Nat.ble (y / 8) 6
  | .prO => l x && (l y || g y || h y)
  | .prD => g x && (l y || g y || h y)

/-- The pattern with code `n` satisfies both. -/
def bothN (k n : Nat) : Bool :=
  force (n / 64 % 64) fun x => force (n % 64) fun y =>
    factN (tyOf (n / 4096)) k x y && lineN (tyOf (n / 4096)) k x y

/-- `t` holds for all numbers of squares on rank `r`. -/
def rowAll (t : Nat → Bool) (r : Nat) : Bool :=
  t (8 * r) && t (8 * r + 1) && t (8 * r + 2) && t (8 * r + 3) && t (8 * r + 4) && t (8 * r + 5) &&
  t (8 * r + 6) && t (8 * r + 7)

theorem rowAll_spec {t : Nat → Bool} (h : ∀ r : Fin 8, rowAll t r.val = true) (K : Sq) : t K.val = true := by
  have h := h ⟨rank K, rank_lt K⟩
  unfold rowAll at h
  simp only [Bool.and_eq_true] at h
  have hf := file_lt K
  have e : K.val = 8 * rank K + file K := by unfold file rank; omega
  rw [e]
  obtain ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  generalize file K = f at hf
  match f, hf with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2
  | 3, _ => exact h3
  | 4, _ => exact h4
  | 5, _ => exact h5
  | 6, _ => exact h6
  | 7, _ => exact h7

def factK (k : Nat) : Bool := (patTab.getD k []).all (bothN k)

theorem fact0 : rowAll factK 0 = true := by decide +kernel
theorem fact1 : rowAll factK 1 = true := by decide +kernel
theorem fact2 : rowAll factK 2 = true := by decide +kernel
theorem fact3 : rowAll factK 3 = true := by decide +kernel
theorem fact4 : rowAll factK 4 = true := by decide +kernel
theorem fact5 : rowAll factK 5 = true := by decide +kernel
theorem fact6 : rowAll factK 6 = true := by decide +kernel
theorem fact7 : rowAll factK 7 = true := by decide +kernel
theorem facts_check : ∀ r : Fin 8, rowAll factK r.val = true :=
  fin8 fact0 fact1 fact2 fact3 fact4 fact5 fact6 fact7

theorem codes_check : (allSq.all fun K => nodupN (patTab.getD K.val [])) = true := by decide +kernel

/-! ## Mirror -/

def mirN (z : Nat) : Nat := 8 * (z / 8) + (7 - z % 8)

def mirK (k : Nat) : Bool :=
  (patTab.getD k []).all fun n =>
    force (4096 * (n / 4096) + 64 * mirN (n / 64 % 64) + mirN (n % 64)) fun m =>
      (patTab.getD (mirN k) []).any (Nat.beq m)

theorem mir0 : rowAll mirK 0 = true := by decide +kernel
theorem mir1 : rowAll mirK 1 = true := by decide +kernel
theorem mir2 : rowAll mirK 2 = true := by decide +kernel
theorem mir3 : rowAll mirK 3 = true := by decide +kernel
theorem mir4 : rowAll mirK 4 = true := by decide +kernel
theorem mir5 : rowAll mirK 5 = true := by decide +kernel
theorem mir6 : rowAll mirK 6 = true := by decide +kernel
theorem mir7 : rowAll mirK 7 = true := by decide +kernel
theorem mir_check : ∀ r : Fin 8, rowAll mirK r.val = true := fin8 mir0 mir1 mir2 mir3 mir4 mir5 mir6 mir7

/-! ## Numbers of patterns -/

/-- Numbers of patterns for the eight squares of the king on rank `r`. -/
def rowNum (DK : Nat) (r : Fin 8) : List Nat :=
  (List.finRange 8).map fun f => (patTab.getD (8 * r.val + f.val) []).countP fun n =>
    (Pat.dec n).near DK ⟨8 * r.val + f.val, by omega⟩

def patNum3 : List (List Nat) :=
  [[10, 13, 17, 24, 24, 17, 13, 10],
   [13, 16, 21, 30, 30, 21, 16, 13],
   [17, 21, 30, 40, 40, 30, 21, 17],
   [29, 36, 48, 66, 66, 48, 36, 29],
   [25, 32, 42, 58, 58, 42, 32, 25],
   [25, 31, 44, 56, 56, 44, 31, 25],
   [20, 24, 32, 44, 44, 32, 24, 20],
   [17, 23, 29, 38, 38, 29, 23, 17]]

theorem num_three : (List.finRange 8).map (rowNum 3) = patNum3 := by decide +kernel

def patNum4 : List (List Nat) :=
  [[22, 27, 32, 39, 39, 32, 27, 22],
   [27, 32, 38, 47, 47, 38, 32, 27],
   [32, 38, 48, 58, 58, 48, 38, 32],
   [49, 58, 72, 91, 91, 72, 58, 49],
   [41, 51, 62, 78, 78, 62, 51, 41],
   [46, 55, 70, 83, 83, 70, 55, 46],
   [38, 45, 54, 66, 66, 54, 45, 38],
   [33, 43, 50, 59, 59, 50, 43, 33]]

theorem num_four : (List.finRange 8).map (rowNum 4) = patNum4 := by decide +kernel

def patNum5 : List (List Nat) :=
  [[40, 48, 55, 47, 47, 55, 48, 40],
   [48, 56, 64, 55, 55, 64, 56, 48],
   [55, 64, 76, 66, 66, 76, 64, 55],
   [57, 66, 80, 91, 91, 80, 66, 57],
   [49, 59, 70, 78, 78, 70, 59, 49],
   [77, 90, 108, 98, 98, 108, 90, 77],
   [63, 74, 85, 76, 76, 85, 74, 63],
   [55, 70, 79, 71, 71, 79, 70, 55]]

theorem num_five : (List.finRange 8).map (rowNum 5) = patNum5 := by decide +kernel

def patNum7 : List (List Nat) :=
  [[84, 78, 72, 65, 65, 72, 78, 84],
   [78, 82, 72, 63, 63, 72, 82, 78],
   [72, 72, 76, 66, 66, 76, 72, 72],
   [75, 74, 80, 91, 91, 80, 74, 75],
   [67, 67, 70, 78, 78, 70, 67, 67],
   [94, 98, 108, 98, 98, 108, 98, 94],
   [100, 105, 95, 86, 86, 95, 105, 100],
   [107, 110, 104, 97, 97, 104, 110, 107]]

theorem num_seven : (List.finRange 8).map (rowNum 7) = patNum7 := by decide +kernel

end Chess.DC
