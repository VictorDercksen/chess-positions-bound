#!/bin/bash
cd /home/claude/r3/tracks/v4/tune; ulimit -v 3000000
nice -n 15 ./transI 1 0 1 > I1.log 2>&1; nice -n 15 ./walkI 1 0 1 24 5 >> I1.log 2>&1; nice -n 15 ./walkI 1 -1 1 1200 >> I1.log 2>&1; GEN=1 nice -n 15 ./walkI 1 0 1 24 4 >> I1.log 2>&1; echo done > I1.done
