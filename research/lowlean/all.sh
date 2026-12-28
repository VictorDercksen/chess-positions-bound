#!/bin/bash
EXTRA="LowOpenA LowOpenB LowOpenC LowOpenD LowOpening"
# compile the generated files one after the other
cd /home/claude/r3/tracks/lowlean; rm -f all.log; S=$(date +%s)
N=$(ls /home/claude/wt-low/ChessBound/LowG[0-9]*.lean | wc -l)
for m in LowData $(seq -f 'LowG%g' 0 $((N-1))) $EXTRA LowMain; do s=$(date +%s); { time ./mem.sh $m 1500; } > one.log 2>&1; echo "$m $(( $(date +%s)-s )) s $(grep -E 'peak|user' one.log | tr '\n' ' ')" >> all.log; if grep -q error one.log; then head -c 3000 one.log >> all.log; echo FAILED >> all.log; exit 1; fi; done
echo "DONE $(( $(date +%s)-S )) s" >> all.log
