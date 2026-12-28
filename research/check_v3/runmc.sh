#!/bin/bash
cd /home/claude/r3/tracks/check_v3; ulimit -v 1000000; while [ ! -f rungr3.done ]; do sleep 5; done
[ -f mc.lst ] || awk '{for(i=1;i<=NF;i++)if($i=="value")print $1,$2,$(i+1)}' ../v3/count3.txt > mc.lst
nice -n 15 ./mc mc.lst 300000 5 mc.txt > mc.log 2>&1 && touch runmc.done
