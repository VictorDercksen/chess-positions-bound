#!/bin/bash
cd /home/claude/r3/tracks/v4/lem
[ -f l10b.txt ] || { nice -n 15 ./l10 > l10.tmp && mv l10.tmp l10b.txt; }
for x in "4 0" "3 0" "0 0" "1 0" "2 0"; do set -- $x; f=l9_$1_$2; [ -f $f.txt ] || { nice -n 15 ./l9 $1 $2 > $f.tmp && mv $f.tmp $f.txt; }; done
[ -f w34_6.txt ] || { nice -n 15 ./w34 6 6 > w34_6.tmp && mv w34_6.tmp w34_6.txt; }
touch runl9.done
