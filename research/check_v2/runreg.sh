#!/bin/bash
cd /home/claude/r3/tracks/check_v2; ulimit -v 1000000
while pgrep -x mark >/dev/null; do sleep 5; done
for s in 0 1 2; do for m in 7 8; do [ $s != 2 ] && [ $m = 8 ] && continue; f=reg_${s}_$m.txt; [ -f $f.done ] && continue; timeout 2400 ./reg $s 11 40 16000000 $m > $f; touch $f.done; done; done
