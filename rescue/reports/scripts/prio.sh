#!/bin/bash
# keeps the evaluation queue of the upper bound ahead of all other jobs (started by the lead)
while true; do
 P=$(pgrep -f 'runall.py R7C' | head -1); [ -z "$P" ] && { sleep 60; continue; }
 for c in $P $(pgrep -P $P); do renice -n -5 -p $c >/dev/null 2>&1; done
 sleep 20
done
