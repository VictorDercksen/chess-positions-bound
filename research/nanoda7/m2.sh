#!/bin/bash
# m2.sh : more measurements, after m1.sh
cd /home/claude/r3/tracks/nanoda7; . ./env.sh
g() { n=$1; shift; python3 roots.py logs/deps3.txt groups/$n.txt "$@"; [ -n "$HEAD" ] && { sed -n "$HEAD" groups/$n.txt > groups/$n.t; mv groups/$n.t groups/$n.txt; wc -l < groups/$n.txt; }; i=""; for m in "$@"; do i="$i ChessBound.$m"; done; while [ $(awk '/MemAvailable/{print int($2/1024)}' /proc/meminfo) -lt ${NEED:-2600} ]; do sleep 5; done; echo "$(date +%T) $n"; python3 run.py $n 1420 -- $i --check= --roots=groups/$n.txt --; }
g t_cb R7CEB00
g t_ca R7Ca22
HEAD=1,300p g t_s1a R7S13E
HEAD=301,700p g t_s1b R7S13E
g t_cf R6CfcS0
g t_cr R6CrR014 R6CrR015
g t_t18 R6XSt18
g t_sp R6XSp0
g t_all R7CEAll
g t_r3 R6XSr22_0 R6XSr22_1 R6XSr21_0
echo FIN
