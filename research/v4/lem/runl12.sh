#!/bin/bash
cd /home/claude/r3/tracks/v4/lem; while [ ! -f runl9.done ]; do sleep 5; done
for x in "4 0" "3 0" "0 0" "1 0" "2 0"; do set -- $x; f=l12_$1_$2; [ -f $f.txt ] || { nice -n 15 ./l12 $1 $2 > $f.tmp && mv $f.tmp $f.txt; }; done; touch runl12.done
