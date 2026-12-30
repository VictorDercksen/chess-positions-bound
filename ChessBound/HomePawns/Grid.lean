import ChessBound.HomePawns.Population

/-! Four labelled knight coordinates. Each bit of a set corresponds to a
base-40 word. Only the ordered representative is used in counting. -/
namespace Chess.HomePawns.Bits
abbrev Cell := Fin 40
abbrev Axis := Fin 4
abbrev Tuple := Axis → Cell

def square (a : Cell) : Sq :=
  if a < 2 then Fin.ofNat 64 a.val else if a < 4 then Fin.ofNat 64 (a.val+4)
  else if a < 36 then Fin.ofNat 64 (a.val+12) else if a < 38 then Fin.ofNat 64 (a.val+20)
  else Fin.ofNat 64 (a.val+24)

def cell (s : Sq) : Cell := Fin.ofNat 40
  (if s.val < 2 then s.val else if s.val < 8 then s.val-4 else if s.val < 48 then s.val-12
   else if s.val < 58 then s.val-20 else s.val-24)

theorem cell_square : ∀ a, cell (square a) = a := by decide +kernel
theorem square_cell : ∀ s, wall s = none → square (cell s) = s := by decide +kernel
theorem free : ∀ a, wall (square a) = none := by decide +kernel
theorem square_inj {a b} : square a = square b ↔ a = b :=
  ⟨fun e => by simpa only [cell_square] using congrArg cell e, congrArg _⟩

def num (t : Tuple) : Nat := (t 0).val + 40*(t 1).val + 1600*(t 2).val + 64000*(t 3).val
def stride (a : Axis) : Nat := 40^a.val
def read (n : Nat) (a : Axis) : Cell := Fin.ofNat 40 (n / stride a)
def size := 2560000

theorem axes : ∀ a : Axis, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by decide
theorem bound (t) : num t < size := by unfold num size; omega

theorem read_num (t) : read (num t) = t := by
  funext a
  apply Fin.ext
  rcases axes a with rfl|rfl|rfl|rfl <;>
    simp [read, num, Fin.ofNat, stride, show (3 : Axis).val = 3 by rfl] <;> omega

theorem num_read {n} (h : n < size) : num (read n) = n := by
  unfold size at h
  simp [num,read,Fin.ofNat,stride, show (3 : Axis).val = 3 by rfl]
  omega

theorem num_inj {t u} : num t = num u ↔ t = u :=
  ⟨fun e => by simpa only [read_num] using congrArg read e, congrArg _⟩

def join {α} (l : List α) (f : α → Nat) := (l.map f).foldr Nat.lor 0

theorem join_bit {α} (l : List α) (f : α → Nat) (i : Nat) :
    (join l f).testBit i = true ↔ ∃ x ∈ l, (f x).testBit i = true := by
  induction l with
  | nil => simp [join]
  | cons a l ih =>
    change (f a ||| join l f).testBit i = true ↔ _
    simp [Nat.testBit_or,ih]

def whole := low size
def neg (x : Nat) := whole ^^^ x
def has (x : Nat) (t : Tuple) := x.testBit (num t)
@[simp] theorem band (x y t) : has (x &&& y) t = (has x t && has y t) := Nat.testBit_and _ _ _
@[simp] theorem bor (x y t) : has (x ||| y) t = (has x t || has y t) := Nat.testBit_or _ _ _
@[simp] theorem bxor (x y t) : has (x ^^^ y) t = (has x t ^^ has y t) := Nat.testBit_xor _ _ _
@[simp] theorem full (t) : has whole t = true := by simp [has,whole,bound]
@[simp] theorem bneg (x t) : has (neg x) t = !has x t := by simp [neg]

def one (t : Tuple) : Nat := 1 <<< num t
@[simp] theorem bone (s t) : has (one s) t = true ↔ t = s := by
  rw [has, one, Nat.shiftLeft_eq, Nat.one_mul,Nat.testBit_two_pow]
  simp [num_inj, eq_comm]

def band40 (a : Axis) (v : Cell) := low (stride a) <<< (v.val * stride a)
def line (a : Axis) (f : Cell → Bool) :=
  tiles (40 * stride a)
    (join ((List.finRange 40).filter f) (band40 a)) (if a = 3 then 0 else 16 - 5*a.val)

theorem line_bit (a f t) : has (line a f) t = f (t a) := by
  have limit : size ≤ 40*stride a*2^(if a = 3 then 0 else 16-5*a.val) := by revert a; decide +kernel
  have single (v : Cell) :
      (band40 a v).testBit (num t % (40*stride a)) = true ↔ t a = v := by
    simp only [band40,Nat.testBit_shiftLeft,low_bit,Bool.and_eq_true,decide_eq_true_eq]
    have e : (t a).val = num t % (40 * stride a) / stride a := by
      rw [Nat.mod_mul_left_div_self]; exact congrArg Fin.val (congrFun (read_num t).symm a)
    rw [Fin.ext_iff,e]
    exact ⟨fun h => Nat.div_eq_of_lt_le h.1 (by rw [Nat.succ_mul v.val]; omega),fun h => by
      have h₁ := Nat.div_mul_le_self (num t % (40*stride a)) (stride a)
      have h₂ := Nat.mod_lt (num t % (40*stride a)) (show 0 < stride a by exact Nat.pow_pos (by decide))
      have h₃ := Nat.mod_add_div (num t % (40*stride a)) (stride a)
      rw [h] at h₁ h₃; rw [Nat.mul_comm _ v.val] at h₃; omega⟩
  rw [has,line,tiles_bit,decide_eq_true (Nat.lt_of_lt_of_le (bound t) limit),Bool.true_and]
  apply Bool.eq_iff_iff.mpr
  rw [join_bit]
  constructor
  · rintro ⟨v,hv,h⟩
    rw [(single v).mp h]; exact (List.mem_filter.mp hv).2
  · intro h
    exact ⟨_,List.mem_filter.mpr ⟨List.mem_finRange (t a),h⟩,(single _).mpr rfl⟩

def eqAt (a : Axis) (s : Sq) := line a (fun x => square x == s)
def relation (a b : Axis) (f : Cell → Cell → Bool) :=
  join (List.finRange 40) fun x => line a (· == x) &&& line b (f x)

@[simp] theorem eqAt_bit (a s t) : has (eqAt a s) t = (square (t a) == s) :=
  line_bit _ _ _

@[simp] theorem rel_bit (a b f t) : has (relation a b f) t = f (t a) (t b) := by
  apply Bool.eq_iff_iff.mpr
  rw [relation,has,join_bit]
  have fold (x) : Nat.testBit x (num t) = has x t := rfl
  simp only [fold,band,line_bit,Bool.and_eq_true,beq_iff_eq,List.mem_finRange,true_and]
  simp

end Chess.HomePawns.Bits
