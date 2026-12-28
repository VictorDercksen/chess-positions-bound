#!/bin/bash
# node graph for k pawns, restartable (every program skips finished files)
cd /home/claude/r3/tracks/v4/frozen_def; k=$1; ulimit -v 2000000; L=../cnt/N$k.log
nice -n 15 ./nodeF $k 0 1 >> $L 2>&1
nice -n 15 ./transF $k 0 1 >> $L 2>&1
nice -n 15 ./walkF $k 0 1 24 5 >> $L 2>&1
nice -n 15 ./walkF $k -1 1 1200 >> $L 2>&1
GEN=1 nice -n 15 ./walkF $k 0 1 24 4 >> $L 2>&1
nice -n 15 ./pathF $k >> $L 2>&1
echo done > ../cnt/N$k.done
