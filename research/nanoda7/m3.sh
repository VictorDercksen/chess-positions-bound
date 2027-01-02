#!/bin/bash
# m3.sh : one theorem of each kind of the module R7S13E
cd /home/claude/r3/tracks/nanoda7; . ./env.sh
while kill -0 $1 2>/dev/null; do sleep 3; done
for k in 'VC[0-9_]*_f[0-9]_eq' 'VC[0-9_]*_G[0-9_]*_ok' 'VC[0-9_]*_G[0-9_]*_eqV' 'VC[0-9_]*_V[0-9]*_ok' 'VC[0-9_]*_x' 'S[0-9_]*_x' 'VC[0-9_]*_E[0-9]*' 'S13_t[0-9]*_f[0-9]_eq' 'VC[0-9]*p[0-9]*q[0-9]*_t[0-9]*_V[0-9]*_ok' 's1_[0-9_]*'; do
 i=$((i+1)); n=p_$i; grep -P "^ChessBound.R7S13E\tChess.R7.$k\t" logs/deps3.txt | cut -f2 | tail -1 > groups/$n.txt; echo "== $(cat groups/$n.txt)"
 while [ $(awk '/MemAvailable/{print int($2/1024)}' /proc/meminfo) -lt 2600 ]; do sleep 5; done
 python3 run.py $n 1420 -- ChessBound.R7S13E --check= --roots=groups/$n.txt -- | grep -v "scan\|Unable\|^]"
done; echo FIN
