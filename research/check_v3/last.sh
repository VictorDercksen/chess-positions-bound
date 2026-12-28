#!/bin/bash
cd /home/claude/r3/tracks/check_v3; ulimit -v 1000000
[ -f f1.done ] || { nice -n 15 ./free zu.txt free.txt > free.log && touch f1.done; }
[ -f all.done ] || { nice -n 15 ./mc all.lst 40000 21 all.txt > all.log && touch all.done; }
mkdir -p gg/game; cd gg/game; for i in $(seq 0 10 50); do [ -f d_$i ] || { PYTHONDONTWRITEBYTECODE=1 PYTHONPATH=/home/claude/r3/tracks/v3/v3a/game:/home/claude/r3/tracks/check_lower nice -n 15 python3 /home/claude/r3/tracks/v3/v3a/game/games3.py ../../hardu.txt 3 $i $((i+10)) games.txt 20 >> games.log 2>&1; touch d_$i; }; done; touch ../../last.done
