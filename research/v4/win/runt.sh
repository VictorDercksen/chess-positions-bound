#!/bin/bash
# restartable: all masks, modes 0 1 2, men 2..$1
cd /home/claude/r3/tracks/v4/win; M=$1
for mode in 0 1 2; do while read w b n; do f=t/T${M}_${w}_${b}_$mode; [ -f $f ] || nice -n 15 ./ttab $w $b $mode $([ $mode = 0 ] && echo 2 || echo 1) $M $f >> runt.log; done < masks.txt; done; touch runt$M.done
