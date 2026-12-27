#!/bin/bash
cd /home/claude/r3/tracks/v2
for i in 3 0 1 2 4 5 6 7 8 9 10 11 12 13 14 15 16; do grep -q "^$i groups" count.log 2>/dev/null || (ulimit -v 2000000; nice -n 15 ./v2count $i >> count.log); done
echo done >> count.log
