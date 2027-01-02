#!/bin/bash
# run8.sh : after t.sh: order.txt without the row modules, then set Z, then the rows. Restartable (done.txt)
cd /home/claude/r3/tracks/tableT8
while pgrep -f "^/bin/bash ./t.sh q.out" >/dev/null; do sleep 10; done
touch done.txt; for m in $(grep "exit 0 " q.out | cut -d' ' -f1); do grep -qx $m done.txt || echo $m >> done.txt; done
[ -s all.log ] && mv all.log all_$(date +%H%M).log
exec ./all.sh
