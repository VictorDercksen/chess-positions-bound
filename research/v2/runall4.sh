#!/bin/bash
# restartable: quiet counts, sample sizes, games, check counts; one process at a time
cd /home/claude/r3/tracks/v2
while pgrep -x v2countX > /dev/null; do sleep 3; done
for i in 17 18; do [ -s chk_$i.txt ] || nice -n 15 ./enumX $i >> enumX.log; done
for i in 16 17 18 0 1 2 3 4 5 6 7 8 9 10 11 13 14 15; do grep -q "^$i groups" countB.log || (ulimit -v 2500000; nice -n 15 ./v2countX $i 1e9 b .98 2 >> countB.log); done
[ -s games_in.txt ] || nice -n 15 ./samp2 500 2026 > games_in.txt
for lo in $(seq 0 50 450); do grep -q "^chunk $lo done" games.log 2>/dev/null || { nice -n 15 python3 games2.py games_in.txt 7$lo $lo $((lo+50)) >> games.log 2>&1; echo "chunk $lo done" >> games.log; }; done
for i in $(seq 0 17); do n=$(sed -n $((i+1))p pairs18.txt | tr ' ' '_'); grep -q "^done $i" size.log 2>/dev/null || { nice -n 15 ./samp3 size 300000 $((40+i)) $i $((i+1)) >> size.log; echo "done $i" >> size.log; }; done
for i in 3 17 1 0 2 4 5 6 8 11 13 16 18 9 7 14 10 15; do grep -q "^c$i groups" countB.log || (ulimit -v 2500000; nice -n 15 ./v2countX $i 1e9 c .85 1 >> countB.log); done
echo done > runall4.done
