. /home/claude/wt-r3/proto/env.sh >/dev/null 2>&1; export MIMALLOC_PURGE_DELAY=0; mkdir -p /tmp/ltj; cd /tmp/ltj
for a in "1000 1" "1000 40001" "100000 1" "100000 8001" "1000000 1" "1000000 801" "4000000 1" "4000000 201"; do set -- $a
cat > t.lean <<L
set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000000
def X : Nat := Nat.div (Nat.pow 2 (8*$1)) 7
def Y : Nat := Nat.div (Nat.pow 2 (8*$1)) 11
def st (y z : Nat) : Nat := Nat.shiftRight (Nat.add (Nat.add (Nat.mul 17 z) (Nat.shiftLeft y 240)) (Nat.mul 13 y)) 241
def it (y : Nat) : Nat → Nat → Nat := fun n => Nat.rec (fun z => z) (fun _ f z => f (st y z)) n
theorem t : Nat.ble 1 (it Y $2 X) = true := by decide +kernel
L
s=$(date +%s.%N); timeout 60 lean t.lean 2>&1 | cut -c1-200 | head -4; e=$(date +%s.%N); echo "bytes $1 steps $2: $(echo "$e - $s" | bc) s"; done
