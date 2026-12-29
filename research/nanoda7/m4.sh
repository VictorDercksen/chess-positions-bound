#!/bin/bash
cd /home/claude/r3/tracks/nanoda7; . ./env.sh
while pgrep -f "^python3 drive.py" >/dev/null; do sleep 2; done
for k in 'S[0-9_]*_G[0-9_]*_ok' 'S[0-9_]*_V[0-9]*_ok' 'BU[0-9_]*_V[0-9]*_ok' 'S13_[0-9_]*_f[0-9]_eq' 'VU[0-9_]*_V[0-9]*_ok' 'S[0-9_]*_G[0-9_]*_eqV' 'VC[0-9_]*_v'; do
 i=$((i+1)); n=q_$i; grep -P "^ChessBound.R7S13E\tChess.R7.$k\t" logs/deps3.txt | sort -t$'\t' -k3n | cut -f2 | tail -1 > groups/$n.txt; echo "== $(cat groups/$n.txt)"
 while [ $(awk '/MemAvailable/{print int($2/1024)}' /proc/meminfo) -lt 2600 ]; do sleep 5; done
 python3 run.py $n 1420 -- ChessBound.R7S13E --check= --roots=groups/$n.txt -- | grep "nanoda {\|MB, d"
done; echo FIN
