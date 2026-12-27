#!/bin/bash
cd /home/claude/r3/tracks/check_v1
for s in 1001 1002 1003 1004; do [ -s mc4_$s.log ] && grep -q TOTAL mc4_$s.log || nice -n 15 ./mcone 100000000 $s - a1g1 > mc4_$s.log; done
