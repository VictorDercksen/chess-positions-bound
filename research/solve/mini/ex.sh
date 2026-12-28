#!/bin/bash
# ex.sh side name fen : replay a settled branch from the checkpoint and check it
s=$1; n=$2; cp ten_$s.bin br/$n.cp; TRUST=1 OM=99 LA=200 BM=2000 timeout 900 ./solve5 $s 6 200 2000 br/$n.txt br/$n.cp "$3" > br/$n.o 2> br/$n.e; rm -f br/$n.cp; cat br/$n.o; [ -s br/$n.txt ] && ./check set $s tb.bin t5 br/$n.txt "$3" | tail -n 2
