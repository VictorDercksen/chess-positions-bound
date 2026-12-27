#!/bin/bash
cd /home/claude/r3/tracks/v2
while pgrep -f runall2.sh > /dev/null; do sleep 5; done
sed -i '/^done/d' countB.log
for i in 17 18; do [ -s chk_$i.txt ] || nice -n 15 ./enumX $i >> enumX.log; done
for i in 17 18; do grep -q "^$i groups" countB.log || (ulimit -v 2500000; nice -n 15 ./v2countX $i 1e9 b .98 2 >> countB.log); done
for i in 17 18; do grep -q "^c$i groups" countB.log || (ulimit -v 2500000; nice -n 15 ./v2countX $i 1e9 c .9 1 >> countB.log); done
echo done >> countB.log
