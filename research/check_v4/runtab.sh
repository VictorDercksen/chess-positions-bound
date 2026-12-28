#!/bin/bash
cd /home/claude/r3/tracks/check_v4; ulimit -v 1000000
for p in "0 0" "0 1" "0 2" "0 8" "1 1" "1 2" "1 4" "1 8" "1 32" "1 64" "1 256" "1 512" "1 1024" "1 2048" "2 2" "2 8" "2 64" "2 1024" "8 8" "8 64"; do set -- $p
 [ -f t/done_$1_$2 ] && continue; nice -n 15 ./tab $1 $2 > t/log_$1_$2.txt 2>&1 && touch t/done_$1_$2; done; touch t/all.done
