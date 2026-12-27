#!/bin/bash
cd /home/claude/r3/tracks/check_v3; ulimit -v 1000000
[ -f allo.done ] || { nice -n 15 ./mco all.lst 40000 21 allo.txt > allo.log && touch allo.done; }
[ -f mco.done ] || { nice -n 15 ./mco mc.lst 300000 5 mcoc.txt > mcoc.log && touch mco.done; }
touch last2.done
