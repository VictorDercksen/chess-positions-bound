#!/bin/bash
cd /home/claude/r3/tracks/cegar
K=../kernel/filtTB; C=../lastmove/filt3; I=../../bench/inv
s(){ grep -q "^## $1\$" score.txt 2>/dev/null && return; nice -n 15 python3 ../../bench/score.py "${@:2}" > s.tmp 2>&1; { echo "## $1"; cat s.tmp; } >> score.txt; }
s "Inv+T6" ./and.sh "$I" ./t6
s "P" ./cage8 1
s "P+O" ./cage8 3
s "C" $C 7
s "C+P+O" ./and.sh "$C 7" "./cage8 3"
s "back1" ./back8 1
s "back12" ./back8 12
s "back100" ./back8 100
s "TB+C" ./and.sh "$K 6" "$C 7"
s "TB+C+P+O" ./and.sh "$K 6" "$C 7" "./cage8 3"
s "TB+C+back100" ./and.sh "$K 6" "$C 7" "./back8 100"
s "TB+C+P+O+back100" ./and.sh "$K 6" "$C 7" "./cage8 3" "./back8 100"
echo DONE >> q8.done
