import ChessSolve.Game

/-! # Boxes of boards

A box gives every square a set of allowed contents, as a 13-bit mask. All 64 masks are packed into one
number, 16 bits per square. This file has the packing and the geometry used by the checker. -/

namespace Chess.Box
open Chess

/-! ## Contents as numbers -/

def kindIx : Kind → Nat
  | .pawn => 1 | .knight => 2 | .bishop => 3 | .rook => 4 | .queen => 5 | .king => 6

/-- 1 to 6: white P N B R Q K; 7 to 12: black. -/
def code : Color → Kind → Nat
  | .white, k => kindIx k
  | .black, k => 6 + kindIx k

/-- 0 is the empty square. -/
def enc : Option Piece → Nat
  | none => 0
  | some q => code q.color q.kind

theorem code_inj {c c' k k'} (h : code c k = code c' k') : c = c' ∧ k = k' := by
  cases c <;> cases c' <;> cases k <;> cases k' <;> first | exact ⟨rfl, rfl⟩ | (exact absurd h (by decide))

theorem code_pos (c k) : code c k ≠ 0 := by cases c <;> cases k <;> decide
theorem code_lt (c k) : code c k < 16 := by cases c <;> cases k <;> decide
theorem enc_lt (x) : enc x < 16 := by
  cases x with | none => decide | some q => exact code_lt _ _

theorem enc_eq_zero {x} (h : enc x = 0) : x = none := by
  cases x with | none => rfl | some q => exact absurd h (code_pos _ _)

theorem enc_eq_code {x c k} (h : enc x = code c k) : x = some ⟨c, k⟩ := by
  cases x with
  | none => exact absurd h.symm (code_pos _ _)
  | some q => obtain ⟨a, b⟩ := code_inj h; cases q; simp only at a b; rw [a, b]

/-! ## Packing -/

def msk (n : Nat) (s : Sq) : Nat := (n >>> (16 * s.val)) % 65536

def put (n : Nat) (s : Sq) (v : Nat) : Nat :=
  n ^^^ ((msk n s ^^^ v) <<< (16 * s.val))

theorem testBit_msk (n : Nat) (s : Sq) (i : Nat) :
    (msk n s).testBit i = (decide (i < 16) && n.testBit (16 * s.val + i)) := by
  rw [msk, show (65536 : Nat) = 2 ^ 16 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]

theorem testBit_put (n : Nat) (s t : Sq) (v i : Nat) (hv : v < 2 ^ 16) (hi : i < 16) :
    (msk (put n s v) t).testBit i = if t = s then v.testBit i else (msk n t).testBit i := by
  rw [testBit_msk, put, Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.testBit_xor, testBit_msk]
  by_cases h : t = s
  · subst h
    simp [hi]
  · have hne : t.val ≠ s.val := fun e => h (Fin.ext e)
    simp only [h, ite_false]
    rw [testBit_msk]
    by_cases hle : 16 * t.val + i ≥ 16 * s.val
    · have h16 : ¬ (16 * t.val + i - 16 * s.val < 16) := by omega
      have : v.testBit (16 * t.val + i - 16 * s.val) = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [hi, h16, this]
    · simp [hi, hle]

/-- The board lies in the box. -/
def Mem (n : Nat) (b : Board) : Prop := ∀ s, (msk n s).testBit (enc (b s)) = true

theorem mem_setSq {n b} (h : Mem n b) (s : Sq) {v : Nat} {x} (hv : v < 2 ^ 16)
    (hx : v.testBit (enc x) = true) : Mem (put n s v) (setSq b s x) := by
  intro t
  rw [testBit_put _ _ _ _ _ hv (enc_lt _)]
  unfold setSq
  by_cases e : t = s
  · simp [e, hx]
  · simp [e, h t]

theorem setSq_self {b : Board} {s x} (h : b s = x) : setSq b s x = b := by
  funext t; unfold setSq; by_cases e : t = s
  · simp [e, h]
  · simp [e]

theorem mem_put_self {n b} (h : Mem n b) (s : Sq) {v : Nat} (hv : v < 2 ^ 16)
    (hx : v.testBit (enc (b s)) = true) : Mem (put n s v) b := by
  have := mem_setSq h s hv hx
  rwa [setSq_self rfl] at this

/-- `a ⊆ b` for masks. -/
def sub (a b : Nat) : Bool := Nat.beq (a &&& b) a

theorem sub_spec {a b i} (h : sub a b = true) (ha : a.testBit i = true) : b.testBit i = true := by
  have := Nat.eq_of_beq_eq_true h
  rw [← this, Nat.testBit_and] at ha
  exact (Bool.and_eq_true _ _ ▸ ha).2

/-- `a` and `b` have no common element. -/
def disj (a b : Nat) : Bool := Nat.beq (a &&& b) 0

theorem disj_spec {a b i} (h : disj a b = true) (ha : a.testBit i = true) : b.testBit i = false := by
  have := Nat.eq_of_beq_eq_true h
  have h2 : (a &&& b).testBit i = false := by rw [this]; exact Nat.zero_testBit i
  rw [Nat.testBit_and, ha] at h2; simpa using h2

/-- One single content. -/
def one (i : Nat) : Nat := 1 <<< i

theorem one_testBit {i j : Nat} (h : (one i).testBit j = true) : j = i := by
  rw [one, Nat.testBit_shiftLeft] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have h2 := h.2
  rw [show (1 : Nat) = 2 ^ 0 from rfl, Nat.testBit_two_pow] at h2
  have : 0 = j - i := by simpa using h2
  have := h.1; omega

theorem one_self (i : Nat) : (one i).testBit i = true := by simp [one, Nat.testBit_shiftLeft]
theorem one_lt {i : Nat} (h : i < 16) : one i < 2 ^ 16 := by
  rw [one, Nat.one_shiftLeft]; exact Nat.pow_lt_pow_right (by decide) h

theorem msk_lt (n s) : msk n s < 2 ^ 16 := Nat.mod_lt _ (by decide)

/-! ## Geometry -/

/-- Directions 0 to 3 are rook directions, 4 to 7 bishop directions. -/
def vec : Nat → Int × Int
  | 0 => (1, 0) | 1 => (-1, 0) | 2 => (0, 1) | 3 => (0, -1)
  | 4 => (1, 1) | 5 => (1, -1) | 6 => (-1, 1) | _ => (-1, -1)

def dirs : List Nat := [0, 1, 2, 3, 4, 5, 6, 7]
def opp : Nat → Nat
  | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2 | 4 => 7 | 5 => 6 | 6 => 5 | _ => 4

def goRay (a b : Nat) : Nat → Nat → List Sq
  | 0, _ => []
  | k+1, s => let t := (s + a - b) % 64; ⟨t, Nat.mod_lt _ (by decide)⟩ :: goRay a b k t

/-- The squares of `ray s (vec e)`, computed with small numbers. -/
def rayT (s : Sq) (e : Nat) : List Sq :=
  let x := s.val % 8; let y := s.val / 8
  match e with
  | 0 => goRay 1 0 (7 - x) s.val
  | 1 => goRay 0 1 x s.val
  | 2 => goRay 8 0 (7 - y) s.val
  | 3 => goRay 0 8 y s.val
  | 4 => goRay 9 0 (min (7 - x) (7 - y)) s.val
  | 5 => goRay 0 7 (min (7 - x) y) s.val
  | 6 => goRay 7 0 (min x (7 - y)) s.val
  | _ => goRay 0 9 (min x y) s.val

theorem rayT_eq (s : Sq) (e : Nat) (he : e ∈ dirs) : rayT s e = ray s (vec e) := by
  have h : ∀ s : Sq, ∀ e ∈ dirs, rayT s e = ray s (vec e) := by decide +kernel
  exact h s e he

def sq (n : Nat) : Sq := ⟨n % 64, Nat.mod_lt _ (by decide)⟩

/-- Squares a knight's move away. -/
def knT (s : Sq) : List Sq :=
  let x := s.val % 8; let y := s.val / 8; let n := s.val
  (if Nat.ble x 6 && Nat.ble y 5 then [sq (n + 17)] else []) ++
  (if Nat.ble x 5 && Nat.ble y 6 then [sq (n + 10)] else []) ++
  (if Nat.ble 1 x && Nat.ble y 5 then [sq (n + 15)] else []) ++
  (if Nat.ble 2 x && Nat.ble y 6 then [sq (n + 6)] else []) ++
  (if Nat.ble x 6 && Nat.ble 2 y then [sq (n - 15)] else []) ++
  (if Nat.ble x 5 && Nat.ble 1 y then [sq (n - 6)] else []) ++
  (if Nat.ble 1 x && Nat.ble 2 y then [sq (n - 17)] else []) ++
  (if Nat.ble 2 x && Nat.ble 1 y then [sq (n - 10)] else [])

theorem mem_knT : ∀ s t : Sq, t ∈ knT s ↔ (knightDirs.any fun d => shift s d == some t) = true := by
  decide +kernel

theorem knT_symm : ∀ s t : Sq, t ∈ knT s ↔ s ∈ knT t := by decide +kernel

/-- Squares from which a pawn of colour `c` attacks `t`. -/
def pawnT (c : Color) (t : Sq) : List Sq :=
  let x := t.val % 8; let y := t.val / 8; let n := t.val
  match c with
  | .white => (if Nat.ble x 6 && Nat.ble 1 y then [sq (n - 7)] else []) ++
      (if Nat.ble 1 x && Nat.ble 1 y then [sq (n - 9)] else [])
  | .black => (if Nat.ble x 6 && Nat.ble y 6 then [sq (n + 9)] else []) ++
      (if Nat.ble 1 x && Nat.ble y 6 then [sq (n + 7)] else [])

theorem mem_pawnT : ∀ (c : Color) (t s : Sq), s ∈ pawnT c t ↔
    (shift t (1, -fwd c) = some s ∨ shift t (-1, -fwd c) = some s) := by
  intro c; cases c <;> decide +kernel

theorem pawnT_from : ∀ (c : Color) (s t : Sq),
    (shift s (1, fwd c) = some t ∨ shift s (-1, fwd c) = some t) → s ∈ pawnT c t := by
  intro c; cases c <;> decide +kernel

/-- King steps: the first square of every ray. -/
def kgT (s : Sq) : List Sq := dirs.flatMap fun e => (rayT s e).take 1

theorem mem_kgT : ∀ s t : Sq, t ∈ kgT s ↔ (kingDirs.any fun d => shift s d == some t) = true := by
  decide +kernel

/-- Rays can be walked backwards: from `d` in the opposite direction we meet `s`, and the squares
in between are the same. -/
theorem ray_back (s : Sq) (e : Nat) (he : e ∈ dirs) (d : Sq) (hd : d ∈ rayT s e) :
    s ∈ rayT d (opp e) ∧
      ∀ x ∈ (rayT d (opp e)).takeWhile (· != s), x ∈ (rayT s e).takeWhile (· != d) := by
  have h : (allSq.all fun s => dirs.all fun e => (rayT s e).all fun d =>
      (rayT d (opp e)).contains s && ((rayT d (opp e)).takeWhile (· != s)).all fun x =>
        ((rayT s e).takeWhile (· != d)).contains x) = true := by decide +kernel
  have h1 := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 h s (List.mem_finRange _)) e he) d hd
  simp only [Bool.and_eq_true] at h1
  exact ⟨by simpa using h1.1, fun x hx => by simpa using List.all_eq_true.1 h1.2 x hx⟩

end Chess.Box
