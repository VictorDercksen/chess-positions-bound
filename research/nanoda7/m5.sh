#!/bin/bash
cd /home/claude/r3/tracks/nanoda7; . ./env.sh
while pgrep -f "^python3 drive.py" >/dev/null; do sleep 2; done
for k in 'S13_06_V2_0_c' 'VC[0-9_]*_V[0-9_]*_c' 'VC[0-9]*p[0-9]*q[0-9]*_t[0-9]*_V[0-9]*_[0-9]*_c' 'VC[0-9_]*_fl' 'S[0-9_]*_f7_eq' 'S13_[0-9]*_v'; do
 i=$((i+1)); n=u_$i; grep -P "^ChessBound.R7S13E\tChess.R7.$k\t" logs/deps3.txt | sort -t$'\t' -k3n | cut -f2 | tail -1 > groups/$n.txt; echo "== $(cat groups/$n.txt)"
 while [ $(awk '/MemAvailable/{print int($2/1024)}' /proc/meminfo) -lt 2600 ]; do sleep 5; done
 python3 run.py $n 1420 -- ChessBound.R7S13E --check= --roots=groups/$n.txt -- | grep "nanoda {\|MB, d"
done; echo FIN
