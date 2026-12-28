#!/bin/bash
cd /home/claude/r3/tracks/v4; mkdir -p samples1; export MC=1
for a in "1 60000" "2 40000" "3 60000" "4 60000" "0 80000"; do set -- $a; f=samples1/$1.txt; [ -f $f ] && continue; nice -n 15 ./samp5 $1 $2 8 150 > samples1/$1.tmp && mv samples1/$1.tmp $f; done
cd win; awk 'function p(x,c){c=0;while(x>0){c+=x%2;x=int(x/2)}return c} p($1)<=1&&p($2)<=1' masks.txt > m1.txt; for mode in 0 1 2; do while read w b n; do f=t/S6_${w}_${b}_$mode; [ -f $f ] || nice -n 15 ./ttab $w $b $mode 6 6 $f >> runt6.log; done < m1.txt; done; touch runt61.done
