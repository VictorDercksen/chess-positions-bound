#!/bin/bash
cd /home/claude/r3/tracks/cegar; while [ ! -f q10.done ]; do sleep 3; done
s(){ grep -q "^## $1\$" score.txt 2>/dev/null && return; nice -n 15 python3 ../../bench/score.py "${@:2}" > s.tmp 2>&1; { echo "## $1"; cat s.tmp; } >> score.txt; }
s "P bishops only" ./cage8b 5
s "Inv+corner" ./and.sh ../../bench/inv ./corner
s "Inv+T6+corner" ./and.sh ../../bench/inv ./t6 ./corner
echo DONE >> q11.done
