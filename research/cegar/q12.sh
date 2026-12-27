#!/bin/bash
cd /home/claude/r3/tracks/cegar; export BIN=cegar5
./run.sh final final.txt all 0:1000 1:12 9:1000 25:1000 25:2000 25:100000000
./run.sh dev r12.txt "t1 a1 d4 d5 d3" 0:1000 1:1000 9:1000
./run.sh test r12.txt "x4 x5" 0:1000 1:1000 9:1000
echo DONE >> q12.done
