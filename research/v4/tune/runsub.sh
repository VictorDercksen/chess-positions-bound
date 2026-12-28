#!/bin/bash
# frozen programs on a subset of the pawn sets
F=/home/claude/r3/tracks/v4/frozen_def; k=$1; D=/home/claude/r3/tracks/v4/tune/k$k; cd $D/run; mkdir -p ../raw/cnt/nodesF ../raw/run; ulimit -v 2500000
if [ ! -e ../P.done ]; then (cd ../raw/run; for i in $(cat ../../idx); do [ -e ../cnt/nodesF/P${k}_$i.txt ] || { [ -e /home/claude/r3/tracks/v4/cnt/nodesF/P${k}_$i.txt ] && cp /home/claude/r3/tracks/v4/cnt/nodesF/P${k}_$i.txt ../cnt/nodesF/ || nice -n 15 $F/nodeF $k $i 1000000 >> ../../log 2>&1; }; done); n=0; for i in $(cat ../idx); do cp ../raw/cnt/nodesF/P${k}_$i.txt ../cnt/nodesF/P${k}_$n.txt; n=$((n+1)); done; touch ../P.done; fi
nice -n 15 $F/transF $k 0 1 >> ../log 2>&1; nice -n 15 $F/walkF $k 0 1 24 5 >> ../log 2>&1; nice -n 15 $F/walkF $k -1 1 600 >> ../log 2>&1; GEN=1 nice -n 15 $F/walkF $k 0 1 24 4 >> ../log 2>&1; nice -n 15 $F/pathF $k >> ../log 2>&1; for o in 0 1 2 3; do OBJ=$o ../../pathG $k >> ../log 2>&1; done; touch ../done
