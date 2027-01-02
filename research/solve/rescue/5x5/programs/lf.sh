#!/bin/bash
# lf.sh n fen OM TH : solve one position with engine advice down to OM men
[ -s br/leaf$1.cp ] || cp br/w_bxa3_keep.bin br/leaf$1.cp; cp br/leaf$1.cp /tmp/lp$1; cat br/w_bxa3_keep.bin /tmp/lp$1 > br/leaf$1.cp; AX=3 FOC=20000 TRUST=1 OM=$3 OT=60 LA=200 BM=1000000000000 ./solve20 w 5 ${4:-600} 20000 br/leaf$1.txt br/leaf$1.cp "$2" > br/leaf$1.o 2> br/leaf$1.e
