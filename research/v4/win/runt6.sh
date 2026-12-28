#!/bin/bash
cd /home/claude/r3/tracks/v4/win; while read w b n; do f=t/S6_${w}_${b}_0; [ -f $f ] || nice -n 15 ./ttab $w $b 0 6 6 $f >> runt6.log; done < masks.txt; touch runt6.done
