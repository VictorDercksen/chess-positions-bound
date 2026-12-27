#!/bin/bash
cd /home/claude/r3/tracks/cegar
export BIN=cegar4
./run.sh test test.txt all 0:2 0:12 0:1000 1:12 9:12 9:1000 9:100000000
./run.sh dev r8.txt "t1 t2 t4 t5 a1 c1 c2 b2 d5 d4 d3" 0:1000 0:100000000 32:1000 129:12 129:1000 137:1000 9:1000
SEEDALL=1 ./run.sh dev r9.txt "t1 t2 t4 a1" 256:2 256:12 256:1000 0:1000 9:1000
echo DONE >> q9.done
