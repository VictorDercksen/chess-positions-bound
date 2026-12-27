#!/bin/bash
# restartable: quiet counts, sample sizes, check counts; one process at a time
cd /home/claude/r3/tracks/v2
for i in 3 17 0 1 2 4 5 6 8 9 7 11 13 16 10 14 15 18; do grep -q "^$i groups" countB.log 2>/dev/null || (ulimit -v 2500000; nice -n 15 ./v2countX $i 1e9 b .98 2 >> countB.log); done
for i in 3 17 1 0 2 4 5 6 8 9 7 11 13 14 10 16 15 18; do grep -q "^c$i groups" countB.log || (ulimit -v 2500000; nice -n 15 ./v2countX $i 1e9 c .85 1 >> countB.log); done
for i in $(seq 0 17); do grep -q "^done $i" size.log 2>/dev/null || { nice -n 15 ./samp3 size 300000 $((40+i)) $i $((i+1)) >> size.log; echo "done $i" >> size.log; }; done
echo done > runall5.done
