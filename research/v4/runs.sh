#!/bin/bash
cd /home/claude/r3/tracks/v4; while [ ! -f win/runt5.done ]; do sleep 5; done
for a in "1 60000" "2 40000" "3 60000" "4 120000" "0 150000"; do set -- $a; f=samples/$1.txt; mkdir -p samples; [ -f $f ] && continue; nice -n 15 ./samp5 $1 $2 7 150 > samples/$1.tmp && mv samples/$1.tmp $f; done; touch samples/done
