#!/bin/bash
cd /home/claude/r3/tracks/check_v2; ulimit -v 1000000
for i in 16 3 0 1 2 4 5 6 7 8 9 10 11 12 13 14 15 17; do [ -f en_$i.done ] || { ./enumall $i >> enumall.txt && touch en_$i.done; }; done
[ -f games.done ] || { shuf --random-source=hard.txt hard.txt | sort -u -R --random-source=hard.txt | head -120 > hard_in.txt; [ -d gwork ] || mkdir gwork; cp ../v2/*.py gwork/; cp ../v2/*.pkl gwork/ 2>/dev/null; cd gwork; timeout 1800 python3 games2.py ../hard_in.txt 77 0 120 > ../games.log 2>&1; cd ..; touch games.done; }
for x in "0 7 12" "1 7 12" "2 7 6" "2 8 6"; do set -- $x; [ -f reg_$1_$2.done ] || { timeout 1800 ./reg $1 21 $3 16000000 $2 > reg_$1_$2.txt; touch reg_$1_$2.done; }; done
