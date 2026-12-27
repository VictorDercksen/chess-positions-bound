#!/bin/bash
# after the first queue's walk plans: remaining classes, before phase D of these classes
cd /home/claude/r3/tracks/check_v1
while pgrep -f "queue.sh|queue2.sh" > /dev/null; do sleep 10; done
for c in b1h7 b1g8 d1h5; do grep -q "^$c start" plan.log || nice -n 15 ./plan5 $c >> plan.log 2>&1; done
grep -q "^b1h2 start" plan.log || nice -n 15 ./plan b1h2 >> plan.log 2>&1
nice -n 15 ./phd
echo done > queue3.done
