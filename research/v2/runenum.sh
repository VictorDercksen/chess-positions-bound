#!/bin/bash
cd /home/claude/r3/tracks/v2
for i in $(seq 0 16); do [ -s vec_$i.txt ] && grep -q "^$i " enum.log 2>/dev/null && continue; echo "$i $(nice -n 15 ./enumS $i)" >> enum.log; done
echo done >> enum.log
