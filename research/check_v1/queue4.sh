#!/bin/bash
cd /home/claude/r3/tracks/check_v1
ulimit -v 1500000
while pgrep -f "queue3.sh" > /dev/null; do sleep 10; done
for c in 12 120 13 36 8 72 35; do grep -q "^conf $c " cnt.log || nice -n 15 ./cnt $c >> cnt.log 2>&1; done
echo "# queue4 done" >> cnt.log
