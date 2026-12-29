#!/bin/bash
# wa.sh seconds : wait for a failure or the end of all.sh, then show the state
cd /home/claude/r3/tracks/tableT8; e=$(( $(date +%s) + $1 ))
while [ $(date +%s) -lt $e ]; do grep -q "FAILED\|^END" all.log 2>/dev/null && break; sleep 5; done
tail -${2:-6} d5.out | cut -c1-200; tail -${2:-6} all.log 2>/dev/null | cut -c1-300; wc -l done.txt order.txt | head -2; date +%H:%M
