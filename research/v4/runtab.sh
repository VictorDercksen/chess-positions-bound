#!/bin/bash
# restartable: six-man tables for the masks with at most one masked cell per colour, three games
cd /home/claude/r3/tracks/v4/win; awk 'function p(x,c){c=0;while(x>0){c+=x%2;x=int(x/2)}return c} p($1)<=1&&p($2)<=1' masks.txt > m1.txt
for mode in 0 1 2; do while read w b n; do f=t/S6_${w}_${b}_$mode; [ -f $f ] || nice -n 15 ./ttab $w $b $mode 6 6 $f >> runt6.log; done < m1.txt; done; touch runt61.done
