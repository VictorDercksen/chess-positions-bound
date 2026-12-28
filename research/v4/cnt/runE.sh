#!/bin/bash
# node graph for k pawns, restartable (every program skips finished files)
cd /home/claude/r3/tracks/v4/cnt; k=$1; ulimit -v 2000000
nice -n 15 ./bin/nodeE $k 0 1 >> E$k.log 2>&1
nice -n 15 ./bin/transE $k 0 1 >> E$k.log 2>&1
nice -n 15 ./bin/walkE $k 0 1 24 5 >> E$k.log 2>&1
nice -n 15 ./bin/walkE $k -1 1 1200 >> E$k.log 2>&1
GEN=1 nice -n 15 ./bin/walkE $k 0 1 24 4 >> E$k.log 2>&1
echo done > E$k.done
