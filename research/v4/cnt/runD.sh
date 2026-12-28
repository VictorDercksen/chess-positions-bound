#!/bin/bash
# node graph for k pawns, restartable (every program skips finished files)
cd /home/claude/r3/tracks/v4/cnt; k=$1; ulimit -v 2000000
sed "s/x/x/" /dev/null
nice -n 15 ./bin/nodeC_D $k 0 1 >> D$k.log 2>&1
nice -n 15 ./bin/transD $k 0 1 >> D$k.log 2>&1
nice -n 15 ./bin/walkD $k 0 1 24 5 >> D$k.log 2>&1
nice -n 15 ./bin/walkD $k -1 1 1200 >> D$k.log 2>&1
GEN=1 nice -n 15 ./bin/walkD $k 0 1 24 4 >> D$k.log 2>&1
echo done > D$k.done
