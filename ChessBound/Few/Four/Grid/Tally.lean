import ChessBound.Few.Four.Grid.Mask

/-! Count set bits with a few operations on whole numbers. Thirteen shifted copies
gather the bits into fields of thirteen, and a remainder adds the fields. -/
namespace Chess.Few.Four.Grid
open Chess.Low (force force_eq)

def comb : Nat → Nat
  | 0 => 0
  | n+1 => 1 + 8192 * comb n

def ones (n y : Nat) : Nat := (List.range n).countP y.testBit

theorem and_comb (n y : Nat) : y &&& comb (n+1) = y % 2 + 8192 * (y / 8192 &&& comb n) := by
  have a : (y &&& comb (n+1)) / 2^13 = y / 2^13 &&& comb (n+1) / 2^13 := Nat.and_div_two_pow ..
  have b : (y &&& comb (n+1)) % 2^13 = (y % 2^13) &&& (comb (n+1) % 2^13) := Nat.and_mod_two_pow ..
  rw [show comb (n+1) / 2^13 = comb n by change (1+8192*comb n)/8192 = _; omega] at a
  rw [show comb (n+1) % 2^13 = 1 by change (1+8192*comb n)%8192 = _; omega,Nat.and_one_is_mod] at b
  have e := Nat.div_add_mod (y &&& comb (n+1)) (2^13)
  rw [a,b] at e
  rw [show (2:Nat)^13 = 8192 from rfl] at e
  generalize y / 8192 &&& comb n = A at *
  omega

theorem ones_add (m n y : Nat) : ones (m+n) y = ones m y + ones n (y / 2^m) := by
  unfold ones
  rw [List.range_add,List.countP_append,List.countP_map]
  congr 1
  apply List.countP_congr
  intro i _
  simp [Nat.testBit_div_two_pow,Nat.add_comm]

def gather (n y : Nat) (k : Nat) : Nat := ((List.range k).map fun i => (y >>> i) &&& comb n).sum

theorem gather_step (n y k : Nat) : gather (n+1) y k =
    ((List.range k).map fun i => (y >>> i) % 2).sum + 8192 * gather n (y / 8192) k := by
  unfold gather
  induction List.range k with
  | nil => rfl
  | cons i l ih =>
    rw [List.map_cons,List.sum_cons,ih,List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,and_comb]
    rw [show (y >>> i) / 8192 = (y / 8192) >>> i by
      simp only [Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,Nat.mul_comm]]
    omega

theorem low_ones (y k : Nat) : ((List.range k).map fun i => (y >>> i) % 2).sum = ones k y := by
  unfold ones
  induction List.range k with
  | nil => rfl
  | cons i l ih =>
    rw [List.map_cons,List.sum_cons,ih,List.countP_cons,Nat.testBit_eq_decide_div_mod_eq,
      Nat.shiftRight_eq_div_pow,Nat.add_comm]
    by_cases h : y / 2^i % 2 = 1
    · simp [h]
    · have : y / 2^i % 2 = 0 := by omega
      simp [this]

theorem gather_ones (n y : Nat) : gather n y 13 % 8191 = ones (13*n) y % 8191 := by
  induction n generalizing y with
  | zero =>
    have h : ∀ l : List Nat, (l.map fun i => (y >>> i) &&& comb 0).sum = 0 := by
      intro l
      induction l with
      | nil => rfl
      | cons i l ih => rw [List.map_cons,List.sum_cons,ih]; exact Nat.and_zero _
    rw [gather,h]; rfl
  | succ n ih =>
    rw [gather_step,low_ones,show 13*(n+1) = 13+13*n by omega,ones_add,show (2:Nat)^13 = 8192 from rfl]
    have := ih (y / 8192)
    generalize gather n (y/8192) 13 = A at *
    generalize ones (13*n) (y/8192) = B at *
    omega

def teeth : Nat := 0x8004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001

/-- Number of set bits below 4096. -/
noncomputable def tally (x : Nat) : Nat :=
  force (Nat.mod x (Nat.pow 2 4096)) fun x => Nat.mod (List.rec (motive := fun _ => Nat) 0
    (fun i _ s => force s fun s => force (Nat.shiftRight x i) fun y => Nat.add (Nat.land y teeth) s)
    [0,1,2,3,4,5,6,7,8,9,10,11,12]) 8191

theorem tally_eq (x : Nat) : tally x = ones 4096 x := by
  have t : teeth = comb 316 := by decide +kernel
  have g : tally x = gather 316 (x % 2^4096) 13 % 8191 := by
    rw [tally,force_eq]
    simp only [force_eq,t]
    rfl
  rw [g,gather_ones]
  have hi : ones (13*316) (x % 2^4096) = ones 4096 x := by
    rw [show 13*316 = 4096+12 from rfl,ones_add]
    have z : x % 2^4096 / 2^4096 = 0 := Nat.div_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos _))
    rw [z]
    have y : ones 12 0 = 0 := by decide
    rw [y,Nat.add_zero]
    unfold ones
    apply List.countP_congr
    intro i hi
    rw [Nat.testBit_mod_two_pow]
    simp [List.mem_range.mp hi]
  rw [hi]
  apply Nat.mod_eq_of_lt
  have : ones 4096 x ≤ (List.range 4096).length := List.countP_le_length
  rw [List.length_range] at this
  omega

end Chess.Few.Four.Grid
