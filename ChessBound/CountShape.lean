import ChessBound.CountKing
/-!
# Shapes seen from a king, and their weights

A shape records for every square whether it is empty, a white or black pawn, the own king, the
enemy king or another man. The own king stands on file `f`, rank `r`. Files are processed from
the king's file outwards on both sides. While doing so we remember which of the three rays on a
side are still unblocked. A man that blocks a ray, or stands a knight's move away from the king,
has a restricted kind; it gets weight 3/4 or 7/8 (times a common factor).
-/

namespace Chess.Count

inductive Sh | e | w | b | o | x | m
  deriving DecidableEq, Repr

/-- Symbol of a square's contents; `c` is the color of the own king. -/
def shOf (c : Color) : Option Piece → Sh
  | none => .e
  | some ⟨.white, .pawn⟩ => .w
  | some ⟨.black, .pawn⟩ => .b
  | some ⟨d, .king⟩ => if d = c then .o else .x
  | some _ => .m

/-- White pawns, black pawns, matched pairs, men, enemy kings. -/
structure Stat where
  (w b m k x : Nat)
  deriving DecidableEq, Repr

def Stat.zero : Stat := ⟨0, 0, 0, 0, 0⟩
def Stat.add (s t : Stat) : Stat := ⟨s.w + t.w, s.b + t.b, s.m + t.m, s.k + t.k, s.x + t.x⟩

/-- Matching state on shape symbols. -/
def stepH : Nat × Nat → Sh → Nat × Nat
  | (w, m), .w => (w + 1, m)
  | (w + 1, m), .b => (w, m + 1)
  | st, _ => st

def cstat (col : List Sh) : Stat :=
  ⟨col.countP (· = .w), col.countP (· = .b), (col.foldl stepH (0, 0)).2, col.countP (· = .m),
    col.countP (· = .x)⟩

def statS : List (List Sh) → Stat
  | [] => .zero
  | col :: R => (cstat col).add (statS R)

/-! ## Formal weighted sums -/

/-- A weighted list of statistics. -/
abbrev FP := List (Stat × Nat)

def ev (P : FP) (φ : Stat → Nat) : Nat := S P fun t => t.2 * φ t.1
def mulF (P Q : FP) : FP := P.flatMap fun p => Q.map fun q => (p.1.add q.1, p.2 * q.2)
def scale (c : Nat) (P : FP) : FP := P.map fun p => (p.1, c * p.2)

theorem ev_append (P Q : FP) (φ : Stat → Nat) : ev (P ++ Q) φ = ev P φ + ev Q φ := S_append _ _ _

theorem ev_flatMap {α : Type} (l : List α) (f : α → FP) (φ : Stat → Nat) :
    ev (l.flatMap f) φ = S l fun a => ev (f a) φ := by unfold ev; rw [S_flatMap]

theorem ev_mul (P Q : FP) (φ : Stat → Nat) :
    ev (mulF P Q) φ = ev P fun s => ev Q fun t => φ (s.add t) := by
  unfold ev mulF
  simp only [S_flatMap, S_map, ← S_mul_left, Nat.mul_assoc]

theorem ev_scale (c : Nat) (P : FP) (φ : Stat → Nat) : ev (scale c P) φ = c * ev P φ := by
  unfold ev scale
  simp only [S_map, ← S_mul_left, Nat.mul_assoc]

theorem ev_mono {P : FP} {φ ψ : Stat → Nat} (h : ∀ s, φ s ≤ ψ s) : ev P φ ≤ ev P ψ :=
  S_mono fun _ _ => Nat.mul_le_mul_left _ (h _)

/-! ## Files with product weights -/

def allSh : List Sh := [.e, .w, .b, .o, .x, .m]

theorem mem_allSh (y : Sh) : y ∈ allSh := by cases y <;> simp [allSh]

/-- All files. -/
def Cols : List (List Sh) := pi (List.replicate 8 allSh)

/-- Product of the cell weights. -/
def wprod : List (Sh → Nat) → List Sh → Nat
  | w :: ws, y :: ys => w y * wprod ws ys
  | _, _ => 1

/-- Generating function of one file with given cell weights. -/
def colF (ws : List (Sh → Nat)) : FP := Cols.map fun col => (cstat col, wprod ws col)

theorem ev_colF (ws : List (Sh → Nat)) (φ : Stat → Nat) :
    ev (colF ws) φ = S Cols fun col => wprod ws col * φ (cstat col) := by
  unfold ev colF; rw [S_map]

/-! ## States and cell weights beside the king's file -/

/-- Which rays (up, horizontal, down) are still open. -/
structure St where
  (u h d : Bool)
  deriving DecidableEq, Repr

def sts : List St :=
  [⟨true, true, true⟩, ⟨true, true, false⟩, ⟨true, false, true⟩, ⟨true, false, false⟩,
   ⟨false, true, true⟩, ⟨false, true, false⟩, ⟨false, false, true⟩, ⟨false, false, false⟩]

theorem mem_sts (s : St) : s ∈ sts := by
  obtain ⟨u, h, d⟩ := s; cases u <;> cases h <;> cases d <;> simp [sts]

def start (r : Nat) : St := ⟨decide (r + 1 ≤ 7), true, decide (1 ≤ r)⟩

/-- States that make sense at distance `i`: off-board rays are closed. -/
def St.valid (r i : Nat) (s : St) : Bool := (!s.u || decide (r + i ≤ 7)) && (!s.d || decide (i ≤ r))
/-- Rays never reopen. -/
def St.sub (s' s : St) : Bool := (!s'.u || s.u) && (!s'.h || s.h) && (!s'.d || s.d)
/-- States that may precede `s'`. -/
def prev (r i : Nat) (s' : St) : List St := sts.filter fun s => s'.sub s && s'.valid r (i + 1)

def emptyAt (col : List Sh) (y : Nat) : Bool := decide (col.getD y .o = .e)

/-- State after reading the file at distance `i`. -/
def next (r i : Nat) (s : St) (col : List Sh) : St :=
  ⟨s.u && decide (r + i + 1 ≤ 7) && emptyAt col (r + i), s.h && emptyAt col r,
   s.d && decide (i + 1 ≤ r) && emptyAt col (r - i)⟩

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

theorem mem_prev (r i : Nat) (s : St) (col : List Sh) : s ∈ prev r i (next r i s col) := by
  unfold prev
  rw [List.mem_filter]
  exact ⟨mem_sts s, by rw [next_sub, next_valid]; rfl⟩

/-- A knight's move from the king. -/
def kn (r i y : Nat) : Bool :=
  (i == 1 && (y == r + 2 || y + 2 == r)) || (i == 2 && (y == r + 1 || y + 1 == r))

/-- Rank from which enemy pawns attack the king of color `c`. -/
def atk (c : Color) (r y : Nat) : Bool :=
  match c with | .black => y + 1 == r | .white => y == r + 1

/-- Symbol of enemy pawns. -/
def pE (c : Color) : Sh := match c with | .black => .w | .white => .b

/-- Symbols compatible with a safe king. -/
def okS (c : Color) (r i y : Nat) : Sh → Bool
  | .o => false
  | .w => decide (1 ≤ y) && decide (y ≤ 6) && !(i == 1 && pE c == .w && atk c r y)
  | .b => decide (1 ≤ y) && decide (y ≤ 6) && !(i == 1 && pE c == .b && atk c r y)
  | .x => !(i == 1 && decide (y ≤ r + 1) && decide (r ≤ y + 1))
  | .e => true
  | .m => true

/-- Weight of a ray square: `opn` tells whether the ray stays open, `can` whether it continues
on the board. -/
def rw' (opn can : Bool) (y : Sh) : Nat :=
  if opn then (if y = .e then 1 else 0)
  else if y = .m then 3 else if y = .e then (if can then 0 else 4) else 4

def cellW (c : Color) (r i : Nat) (s s' : St) (y : Nat) (a : Sh) : Nat :=
  if okS c r i y a then
    if s.u && y == r + i then rw' s'.u (decide (r + i + 1 ≤ 7)) a
    else if s.h && y == r then rw' s'.h true a
    else if s.d && y + i == r then rw' s'.d (decide (i + 1 ≤ r)) a
    else if kn r i y then (if a = .m then 7 else 8) else 1
  else 0

/-- Classes of men: orthogonal blocker, diagonal blocker, knight's move away, free. -/
inductive Cls | O | G | H | F
  deriving DecidableEq, Repr

def cls (r i : Nat) (s : St) (y : Nat) : Cls :=
  if s.u && y == r + i then .G
  else if s.h && y == r then .O
  else if s.d && y + i == r then .G
  else if kn r i y then .H else .F

def wsS (c : Color) (r i : Nat) (s s' : St) : List (Sh → Nat) :=
  (List.range 8).map (cellW c r i s s')

/-- State and weight after the files of a side, listed from the farthest to the nearest. -/
def run (c : Color) (r : Nat) : List (List Sh) → St × Nat
  | [] => (start r, 1)
  | col :: R =>
    let p := run c r R
    let s' := next r (R.length + 1) p.1 col
    (s', p.2 * wprod (wsS c r (R.length + 1) p.1 s') col)

def opn (s : St) : Nat := s.u.toNat + s.h.toNat + s.d.toNat

/-- Number of squares a knight's move away in the first `n` files of a side. -/
def knT (r : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => knT r n + S (List.range 8) fun y => (kn r (n + 1) y).toNat

/-- Final factor; it makes the product of the common factors equal to `2 ^ 18` on every side. -/
def endW (r n : Nat) (s : St) : Nat :=
  if n = 0 then 2 ^ 18 else 4 ^ opn s * (4 ^ (3 - opn (start r)) * 8 ^ (4 - knT r n))

/-- Generating function of the first `n` files of a side, by final state. -/
def dpA (c : Color) (r : Nat) : Nat → St → FP
  | 0, s => if s = start r then [(.zero, 1)] else []
  | n + 1, s' => (prev r (n + 1) s').flatMap fun s => mulF (colF (wsS c r (n + 1) s s')) (dpA c r n s)

def sideF (c : Color) (r n : Nat) : FP := sts.flatMap fun s => scale (endW r n s) (dpA c r n s)

/-- Contents of the files of a side. -/
def Side (n : Nat) : List (List (List Sh)) := pi (List.replicate n Cols)

theorem Stat.zero_add (s : Stat) : Stat.zero.add s = s := by simp [Stat.zero, Stat.add]
theorem Stat.add_zero (s : Stat) : s.add .zero = s := by simp [Stat.zero, Stat.add]
theorem Stat.add_assoc (s t u : Stat) : (s.add t).add u = s.add (t.add u) := by
  simp [Stat.add, Nat.add_assoc]

theorem dpA_ge (c : Color) (r n : Nat) (s' : St) (φ : Stat → Nat) :
    S (Side n) (fun R => if (run c r R).1 = s' then (run c r R).2 * φ (statS R) else 0) ≤
      ev (dpA c r n s') φ := by
  induction n generalizing s' φ with
  | zero =>
    simp only [Side, List.replicate_zero, S_pi_nil, run, statS, dpA]
    by_cases h : start r = s'
    · subst h; simp [ev]
    · simp [h]
  | succ n ih =>
    simp only [Side, List.replicate_succ, S_pi_cons, dpA, ev_flatMap, ev_mul, ev_colF]
    rw [S_comm (prev r (n + 1) s') Cols]
    apply S_mono; intro col _
    have h1 : ∀ s, wprod (wsS c r (n + 1) s s') col *
        S (Side n) (fun R => if (run c r R).1 = s then (run c r R).2 *
          φ ((cstat col).add (statS R)) else 0) ≤
        wprod (wsS c r (n + 1) s s') col * ev (dpA c r n s) fun t => φ ((cstat col).add t) :=
      fun s => Nat.mul_le_mul_left _ (ih s fun t => φ ((cstat col).add t))
    refine Nat.le_trans ?_ (S_mono fun s _ => h1 s)
    simp only [← S_mul_left]
    rw [S_comm (prev r (n + 1) s') (Side n)]
    apply S_mono; intro R hR
    have hl : R.length = n := by
      have := length_of_mem_pi hR; simpa using this
    simp only [run, hl]
    split
    · rename_i h
      have hm : (run c r R).1 ∈ prev r (n + 1) s' := h ▸ mem_prev r (n + 1) (run c r R).1 col
      refine Nat.le_trans (Nat.le_of_eq ?_) (S_le_of_mem hm _)
      simp only [ite_true, h, statS]; ac_rfl
    · exact Nat.zero_le _

theorem sideF_ge (c : Color) (r n : Nat) (φ : Stat → Nat) :
    S (Side n) (fun R => (run c r R).2 * endW r n (run c r R).1 * φ (statS R)) ≤
      ev (sideF c r n) φ := by
  unfold sideF
  rw [ev_flatMap]
  simp only [ev_scale]
  refine Nat.le_trans ?_ (S_mono fun s _ => Nat.mul_le_mul_left _ (dpA_ge c r n s φ))
  simp only [← S_mul_left]
  rw [S_comm]
  apply S_mono; intro R _
  refine Nat.le_trans (Nat.le_of_eq ?_) (S_le_of_mem (mem_sts (run c r R).1) _)
  simp only [ite_true]; ac_rfl

/-! ## The king's file -/

def okK (r y : Nat) : Sh → Bool
  | .o => false
  | .w => decide (1 ≤ y) && decide (y ≤ 6)
  | .b => decide (1 ≤ y) && decide (y ≤ 6)
  | .x => !(decide (y ≤ r + 1) && decide (r ≤ y + 1))
  | .e => true
  | .m => true

/-- Cell weights on the king's file if the first man below (above) the king is at distance `d`
(`u`). -/
def kcW (r d u y : Nat) (a : Sh) : Nat :=
  if y = r then (if a = .o then 1 else 0)
  else if okK r y a then
    let t := if y < r then r - y else y - r
    let f := if y < r then d else u
    if t < f then (if a = .e then 1 else 0)
    else if t = f then (if a = .m then 3 else if a = .e then 0 else 4) else 1
  else 0

def endK (r d u : Nat) : Nat := (if u = 8 - r then 4 else 1) * (if d = r + 1 then 4 else 1)

def wsK (r d u : Nat) : List (Sh → Nat) := (List.range 8).map (kcW r d u)

/-- Guessed distances of the first men. -/
def guesses (r : Nat) : List (Nat × Nat) :=
  (List.range (r + 1)).flatMap fun d => (List.range (8 - r)).map fun u => (d + 1, u + 1)

def kingF (r : Nat) : FP :=
  (guesses r).flatMap fun g => scale (endK r g.1 g.2) (colF (wsK r g.1 g.2))

/-- Distance to the first man in direction up, `8 - r` if there is none. -/
def upD (r : Nat) (col : List Sh) : Nat :=
  ((List.range (8 - r)).find? fun j => j + 1 == 8 - r || !emptyAt col (r + j + 1)).getD 0 + 1

def dnD (r : Nat) (col : List Sh) : Nat :=
  ((List.range (r + 1)).find? fun j => j == r || !emptyAt col (r - (j + 1))).getD 0 + 1

def kingW1 (r : Nat) (col : List Sh) : Nat :=
  endK r (dnD r col) (upD r col) * wprod (wsK r (dnD r col) (upD r col)) col

theorem find_mem {α : Type} {l : List α} {q : α → Bool} {d : α} (h : ∃ x ∈ l, q x = true) :
    (l.find? q).getD d ∈ l ∧ q ((l.find? q).getD d) = true := by
  cases hf : l.find? q with
  | none =>
    obtain ⟨x, hx, hq⟩ := h
    have := List.find?_eq_none.1 hf x hx
    exact (this hq).elim
  | some a => exact ⟨List.mem_of_find?_eq_some hf, List.find?_some hf⟩

theorem dn_spec (r : Nat) (col : List Sh) : ∃ j, dnD r col = j + 1 ∧ j ≤ r ∧
    (j = r ∨ emptyAt col (r - (j + 1)) = false) ∧
    ∀ j' < j, emptyAt col (r - (j' + 1)) = true := by
  let q : Nat → Bool := fun j => j == r || !emptyAt col (r - (j + 1))
  have h := find_mem (l := List.range (r + 1)) (q := q) (d := 0) ⟨r, by simp, by simp [q]⟩
  refine ⟨_, rfl, ?_, ?_, ?_⟩
  · have := h.1; rw [List.mem_range] at this; exact Nat.le_of_lt_succ this
  · have := h.2
    simp only [q, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at this
    exact this
  · intro j' hj'
    cases hf : (List.range (r + 1)).find? q with
    | none => rw [show ((List.range (r + 1)).find? fun j => j == r ||
        !emptyAt col (r - (j + 1))) = none from hf] at hj'; simp at hj'
    | some a =>
      rw [show ((List.range (r + 1)).find? fun j => j == r ||
        !emptyAt col (r - (j + 1))) = some a from hf] at hj'
      have := (List.find?_range_eq_some.1 hf).2.2 j' hj'
      simp only [q, Bool.not_or, Bool.and_eq_true, Bool.not_not] at this
      exact this.2

theorem up_spec (r : Nat) (hr : r < 8) (col : List Sh) : ∃ j, upD r col = j + 1 ∧ j ≤ 7 - r ∧
    (j + 1 = 8 - r ∨ emptyAt col (r + j + 1) = false) ∧
    ∀ j' < j, emptyAt col (r + j' + 1) = true := by
  let q : Nat → Bool := fun j => j + 1 == 8 - r || !emptyAt col (r + j + 1)
  have h := find_mem (l := List.range (8 - r)) (q := q) (d := 0)
    ⟨7 - r, by rw [List.mem_range]; omega, by
      simp only [q, Bool.or_eq_true, beq_iff_eq]; left; omega⟩
  refine ⟨_, rfl, ?_, ?_, ?_⟩
  · have := h.1; rw [List.mem_range] at this
    show ((List.range (8 - r)).find? q).getD 0 ≤ 7 - r
    omega
  · have := h.2
    simp only [q, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at this
    exact this
  · intro j' hj'
    cases hf : (List.range (8 - r)).find? q with
    | none => rw [show ((List.range (8 - r)).find? fun j => j + 1 == 8 - r ||
        !emptyAt col (r + j + 1)) = none from hf] at hj'; simp at hj'
    | some a =>
      rw [show ((List.range (8 - r)).find? fun j => j + 1 == 8 - r ||
        !emptyAt col (r + j + 1)) = some a from hf] at hj'
      have := (List.find?_range_eq_some.1 hf).2.2 j' hj'
      simp only [q, Bool.not_or, Bool.and_eq_true, Bool.not_not] at this
      exact this.2

theorem guess_mem (r : Nat) (hr : r < 8) (col : List Sh) :
    (dnD r col, upD r col) ∈ guesses r := by
  obtain ⟨j, h1, h2, _⟩ := dn_spec r col
  obtain ⟨l, h3, h4, _⟩ := up_spec r hr col
  unfold guesses
  rw [List.mem_flatMap]
  refine ⟨j, by rw [List.mem_range]; omega, ?_⟩
  rw [List.mem_map]
  exact ⟨l, by rw [List.mem_range]; omega, by rw [h1, h3]⟩

theorem kingF_ge (r : Nat) (hr : r < 8) (φ : Stat → Nat) :
    S Cols (fun col => kingW1 r col * φ (cstat col)) ≤ ev (kingF r) φ := by
  unfold kingF
  rw [ev_flatMap]
  simp only [ev_scale, ev_colF, ← S_mul_left]
  rw [S_comm]
  apply S_mono; intro col _
  have h1 : (dnD r col, upD r col) ∈ guesses r := guess_mem r hr col
  refine Nat.le_trans (Nat.le_of_eq ?_) (S_le_of_mem h1 _)
  simp only [kingW1, Nat.mul_assoc]

/-- Generating function for a king on file `f`, rank `r`. -/
def totF (c : Color) (r f : Nat) : FP :=
  mulF (kingF r) (mulF (sideF c r (7 - f)) (sideF c r f))

theorem totF_ge (c : Color) (r f : Nat) (hr : r < 8) (φ : Stat → Nat) :
    S Cols (fun col => S (Side (7 - f)) fun R => S (Side f) fun L =>
      kingW1 r col * (((run c r R).2 * endW r (7 - f) (run c r R).1) *
        ((run c r L).2 * endW r f (run c r L).1)) *
        φ ((cstat col).add ((statS R).add (statS L)))) ≤ ev (totF c r f) φ := by
  unfold totF
  rw [ev_mul]
  refine Nat.le_trans ?_ (kingF_ge r hr _)
  apply S_mono; intro col _
  simp only [Nat.mul_assoc, S_mul_left]
  apply Nat.mul_le_mul_left
  rw [ev_mul]
  refine Nat.le_trans ?_ (sideF_ge c r (7 - f) _)
  apply S_mono; intro R _
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul_left
  refine Nat.le_trans (Nat.le_of_eq ?_) (sideF_ge c r f _)
  apply S_congr; intro L _; ac_rfl

end Chess.Count
