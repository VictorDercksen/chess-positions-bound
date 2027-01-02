#!/bin/bash
# ex.sh side name fen checkpoint : replay a settled branch from the checkpoint, repair loose ends (BM = work limit), check it
s=$1; n=$2; cp $4 br/$n.cp; AX=2 FOC=400000 TRUST=1 OM=14 OT=40 LA=200 BM=${BM:-1000000} nice ./solve21 $s 4 250 ${B0:-300000} br/$n.txt br/$n.cp "$3" > br/$n.o 2> br/$n.e; cat br/$n.o; [ -s br/$n.txt ] && rm -f br/$n.cp && ./check2 set $s tb.bin t5 br/$n.txt "$3" | tee br/$n.check | tail -n 2
