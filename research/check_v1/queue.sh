#!/bin/bash
# one job at a time: walk plans, then phase D, then exact counts
cd /home/claude/r3/tracks/check_v1
while pgrep -f runplan.sh > /dev/null; do sleep 5; done
./runplan.sh
nice -n 15 ./phd 
for c in 12 40 120 13 36 14 35 10; do grep -q "^conf $c " cnt.log 2>/dev/null || nice -n 15 ./cnt $c >> cnt.log 2>&1; done
echo "# queue done" >> cnt.log
