#!/bin/bash
cd /home/claude/r3/tracks/cegar; export BIN=cegar4
./run.sh test r10.txt "x4" 25:1000 25:100000000 27:1000 9:2000 9:1000
./run.sh test r10.txt "x5" 25:1000 25:100000000 27:1000 9:2000 9:1000
echo DONE >> q10.done
