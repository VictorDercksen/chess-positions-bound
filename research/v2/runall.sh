#!/bin/bash
cd /home/claude/r3/tracks/v2
for i in 3 1 0 2 4 5 6 7 8 9 10 11 12 13 14 15 16; do [ -s chk_$i.txt ] || nice -n 15 ./enumX $i >> enumX.log; done
for i in 3 1 0 2 4 5 6 7 8 9 10 11 12 13 14 15 16; do grep -q "^$i groups" countB.log 2>/dev/null || (ulimit -v 2500000; nice -n 15 ./v2countX $i 1e9 b .98 2 >> countB.log); done
for i in 3 1 0 2 4 5 6 7 8 9 11 13 16 14 12 10 15; do grep -q "^c$i groups" countB.log 2>/dev/null || (ulimit -v 2500000; nice -n 15 ./v2countX $i 1e9 c .9 1 >> countB.log); done
echo done >> countB.log
