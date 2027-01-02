#!/bin/bash
# m1.sh : measurements, one after the other
cd /home/claude/r3/tracks/nanoda7; . ./env.sh
g() { n=$1; shift; python3 roots.py logs/deps.txt groups/$n.txt "$@"; i=""; for m in "$@"; do i="$i ChessBound.$m"; done; python3 run.py $n 1420 -- $i --check= --roots=groups/$n.txt --; }
g t_s1 R7S13E
g t_cb R7CEB00 R7CEB01 R7CEB02
g t_t18 R6XSt18
g t_ca R7Ca22
echo FIN
