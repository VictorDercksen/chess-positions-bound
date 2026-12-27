#!/bin/bash
cd /home/claude/r3/tracks/check_v1
for c in a1g1 a1h1 a1h2 a1h4 a1h5 a1h7 a1h8 b1h2 b1h4 b1h5 b1h7 b1b8 b1d8 b1e8 b1g8 d1h5; do grep -q "^$c start" plan.log && continue; nice -n 15 timeout 1500 ./plan $c >> plan.log 2>&1; echo "# $c exit $?" >> plan.log; done
echo "# all done" >> plan.log
