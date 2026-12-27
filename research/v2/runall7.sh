#!/bin/bash
# restartable: last quiet counts, sample sizes, new games, check counts with a time limit per class; one process at a time
cd /home/claude/r3/tracks/v2
while pgrep -x v2countX > /dev/null; do sleep 3; done
for i in 15 18; do grep -q "^$i groups" countB.log || (ulimit -v 1000000; nice -n 15 ./v2countX $i 1e9 b .98 2 >> countB.log); done
for i in $(seq 0 17); do grep -q "^done $i" size.log 2>/dev/null || { nice -n 15 ./samp3 size 300000 $((40+i)) $i $((i+1)) >> size.log; echo "done $i" >> size.log; }; done
[ -s games_in6.txt ] || nice -n 15 ./samp2 150 606 > games_in6.txt
for lo in 0 50 100; do grep -q "^chunk6 $lo done" games6.log 2>/dev/null || { nice -n 15 python3 games2.py games_in6.txt 6$lo $lo $((lo+50)) >> games6.log 2>&1; echo "chunk6 $lo done" >> games6.log; }; done
for i in 3 17 1 0 2 4 5 6 8 9 7 13 10 14 11 15; do grep -q "^c$i groups" countB.log || (ulimit -v 1000000; nice -n 15 ./v2countX $i 330 c .97 2 >> countB.log); done
echo done > runall7.done
