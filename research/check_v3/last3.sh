#!/bin/bash
cd /home/claude/r3/tracks/check_v3; while [ ! -f last2.done ]; do sleep 3; done
# definition: larger comparison with the author's member()
awk 'NR%60==7' all.lst > def.lst; ulimit -v 1000000; [ -f def.done ] || { nice -n 15 ./mc def.lst 20000 31 def.txt 1 > def.log && touch def.done; }
exec ./last.sh
