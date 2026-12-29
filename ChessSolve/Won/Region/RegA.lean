import ChessSolve.Won.Region.RegCanon

/-!
# White king a1, black king a8

The region consists of the files d to h and the squares c3 to c6.
-/

namespace Chess.WonRegion.A
open Chess.Low

def nsL : List (Nat × Nat × List Nat) :=
  [(18, 19, [18, 26, 34, 42]), (27, 19, []), (19, 11, []), (11, 3, []), (35, 36, [35, 43, 51, 59]),
   (3, 4, [3, 11, 19, 27]), (36, 28, [60, 61, 62, 63]), (28, 20, [52, 53, 54, 55]),
   (20, 12, [44, 45, 46, 47]), (12, 4, [36, 37, 38, 39]),
   (4, 0, [4, 5, 6, 7, 12, 13, 14, 15, 20, 21, 22, 23, 28, 29, 30, 31])]

def sqs (l : List Nat) : List Sq := l.map (Fin.ofNat 64)

def ns : List Node := nsL.map fun n => (n.1, n.2.1, sqs n.2.2)

/-- What may stand on each square. -/
def msk (n : Nat) : Nat :=
  match n with
  | 0 => 0x40 | 56 => 0x1000
  | 1 | 8 => 0x33c | 9 => 0x53c
  | 57 | 48 => 0xf0c | 49 => 0xf14
  | 10 | 17 => 0xe3d | 50 | 41 => 0xf39
  | _ => 0xf3d

def G : Geo where
  A0 s := msk s.val
  ns := ns
  ex := sqs [2, 10, 17, 25, 33, 41, 50, 58, 16, 24, 32, 40]

def fr : Frame where
  G := G
  w1 := 1
  w1' := 2
  w2 := 8
  w2' := 16
  wd := 9
  b1 := 57
  b1' := 58
  b2 := 48
  b2' := 40
  bd := 49
  wk := 0
  bk := 56

/-- Rooks and queens 0, knights 1, bishops 2. -/
def kd (j : Nat) : Nat :=
  if j == 2 || j == 8 then 1 else if j == 3 || j == 9 then 2 else 0

def outL (s j : Nat) : Nat × Nat :=
  let g := fun (a b c : Nat) => match kd j with | 0 => a | 1 => b | _ => c
  match s with
  | 2 => (3, g 3 19 11)
  | 10 => (3, g 11 27 19)
  | 17 => (18, g 18 34 26)
  | 25 => (18, g 26 42 34)
  | 33 => (18, g 34 18 26)
  | 41 => (18, g 42 26 34)
  | 50 => (35, g 51 35 43)
  | 58 => (35, g 59 43 51)
  | 16 => (18, g 18 26 34)
  | 24 => (18, g 26 18 42)
  | 32 => (18, g 34 26 18)
  | _ => (18, g 42 34 26)

def tabs : Tabs where
  out _ s j := let q := outL s.val j; ⟨sqs [q.2], q.1, sqs [q.2]⟩
  xd _ s :=
    let k := fun (a b c : List Nat) (j : Nat) => sqs (match kd j with | 0 => a | 1 => b | _ => c)
    match s.val with
    | 8 => ⟨18, 26, sqs [18], sqs [24], k [16, 18] [18] [26], sqs [8]⟩
    | 1 => ⟨3, 3, sqs [11, 19], [], k [2, 10, 11] [11] [19], sqs [1]⟩
    | 9 => ⟨18, 18, sqs [26], [], k [25, 26] [26] [26], sqs [9]⟩
    | 48 => ⟨18, 34, sqs [42], sqs [32], k [40, 42] [42] [34], sqs [48]⟩
    | 57 => ⟨35, 59, sqs [51, 43], [], k [58, 50, 51] [51] [43], sqs [57]⟩
    | _ => ⟨18, 42, sqs [34], [], k [33, 34] [34] [34], sqs [49]⟩

theorem okNs : okN G.ns = true := by decide +kernel

theorem ck : fr.ck = true := by decide +kernel

end Chess.WonRegion.A
