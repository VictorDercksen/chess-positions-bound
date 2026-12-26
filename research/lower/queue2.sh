#!/bin/bash
cd /home/claude/r3/tracks/lower
while pgrep -f v1test.py >/dev/null; do sleep 5; done
nice ./nodes > nodes.log 2>&1
pkill -CONT phaseD
while pgrep -x phaseD >/dev/null; do sleep 5; done
python3 filter.py > filter.log 2>&1
nice ./links classD_final.txt 3 > links.log 2>&1
nice ./count1 classD_final.txt 0 999 1 > count1.log 2>&1
