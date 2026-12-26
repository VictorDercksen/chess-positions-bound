# kernel throughput for the packed step: out = sum w_i * (x_i << s_i) & mask, plus block extraction. ltest.py BYTES NOPS
import random,sys
B=int(sys.argv[1]);N=int(sys.argv[2]);random.seed(1)
x=random.getrandbits(8*B)|1;y=random.getrandbits(8*B)|1
def step(z): return (17*z+(y<<240)+13*y)>>241
z=x
for _ in range(N): z=step(z)
print("""set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000000
def X : Nat := 0x%x
def Y : Nat := 0x%x
def st (y z : Nat) : Nat := Nat.shiftRight (Nat.add (Nat.add (Nat.mul 17 z) (Nat.shiftLeft y 240)) (Nat.mul 13 y)) 241
def it (y : Nat) : Nat → Nat → Nat := fun n => Nat.rec (fun z => z) (fun _ f z => f (st y z)) n
theorem t : Nat.beq (it Y %d X) 0x%x = true := by decide +kernel"""%(x,y,N,z))
