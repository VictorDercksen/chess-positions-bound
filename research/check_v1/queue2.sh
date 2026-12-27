#!/bin/bash
cd /home/claude/r3/tracks/check_v1
while pgrep -f queue.sh > /dev/null; do sleep 10; done
nice -n 15 ./comp 20000 < hard.txt > comp_hard.log
shuf -n 1000 --random-source=mem.txt mem.txt | nice -n 15 ./comp 20000 > comp_1000.log
cd gsolve; nice -n 15 python3 v1testb.py h40.txt 40 902 > hard902.log 2>&1
