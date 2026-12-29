#!/bin/bash
# restartable: compiles the modules of order.txt one after the other; done.txt has the finished ones
exec 9>/tmp/r7t_bg.lock; flock 9
cd /home/claude/r3/tracks/tableT8; touch done.txt
while read m; do grep -qx "$m" done.txt && continue
 r=$(HD=12 WD=300 TO=3000 ./M.sh $m 9>&-); l=$(echo "$r" | tail -1); echo "$m $l $(date +%H:%M)" >> all.log
 case "$l" in "exit 0 "*) echo $m >> done.txt;; *) echo "$r" >> all.log; echo FAILED $m >> all.log; [ -n "$KEEP" ] || break;; esac
done < order.txt; echo END >> all.log
