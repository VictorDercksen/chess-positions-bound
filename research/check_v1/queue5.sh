#!/bin/bash
cd /home/claude/r3/tracks/check_v1
grep -q "^d1h5 start" plan.log || nice -n 15 ./plan5 d1h5 >> plan.log 2>&1
nice -n 15 ./phd
ulimit -v 1500000
for c in 12 120 13 36; do grep -q "^conf $c  exact" cnt.log || nice -n 15 ./cnt $c >> cnt.log 2>&1; done
(cd gsolve; for s in 903 904 905; do nice -n 15 python3 v1testb.py h40.txt 40 $s > hard$s.log 2>&1; done)
for c in 8 72 35 16; do grep -q "^conf $c  exact" cnt.log || nice -n 15 ./cnt $c >> cnt.log 2>&1; done
echo "# queue5 done" >> cnt.log
