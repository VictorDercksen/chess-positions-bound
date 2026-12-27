#!/bin/bash
# restartable: rest of the quiet counts, check counts (share of the groups by weight as given), sample sizes; one process at a time
cd /home/claude/r3/tracks/v2
while pgrep -x v2countX > /dev/null; do sleep 3; done
for i in 15 18; do grep -q "^$i groups" countB.log || (ulimit -v 2500000; nice -n 15 ./v2countX $i 1e9 b .98 2 >> countB.log); done
for z in "3 .98 2" "17 .98 2" "1 .97 2" "2 .97 2" "4 .95 2" "0 .95 2" "5 .9 1" "6 .9 1" "8 .9 1" "9 .85 1" "7 .8 1" "13 .8 1" "11 .7 1" "10 .65 1" "14 .6 1" "15 .4 1" "16 .7 1"; do set -- $z; grep -q "^c$1 groups" countB.log || (ulimit -v 2500000; nice -n 15 ./v2countX $1 1e9 c $2 $3 >> countB.log); done
for i in $(seq 0 17); do grep -q "^done $i" size.log 2>/dev/null || { nice -n 15 ./samp3 size 300000 $((40+i)) $i $((i+1)) >> size.log; echo "done $i" >> size.log; }; done
echo done > runall6.done
