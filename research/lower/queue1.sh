#!/bin/bash
# sequential queue: rest of phaseD, links, count (one process at a time)
cd /home/claude/r3/tracks/lower
while pgrep -f v1test.py >/dev/null; do sleep 5; done
pkill -CONT phaseD
while pgrep -x phaseD >/dev/null; do sleep 5; done
cp classD.txt classD_final.txt
nice ./links classD_final.txt 3 > links.log 2>&1
nice ./count1 classD_final.txt 0 999 1 > count1.log 2>&1
