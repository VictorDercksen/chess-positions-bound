#!/bin/bash
# Black's four open branches, one process each, growing work limits; a branch that does not close is tried again in the next round
for r in 1 2 3 4 5 6; do for z in "b_a3|rnbqk/ppppp/P4/1PPPP/RNBQK b" "b_e3|rnbqk/ppppp/4P/PPPP1/RNBQK b" "b_c3|rnbqk/ppppp/2P2/PP1PP/RNBQK b" "b_d3|rnbqk/ppppp/3P1/PPP1P/RNBQK b"; do n=${z%%|*}; grep -q VERIFIED br/log_$n 2>/dev/null && continue; h=bm.bin; [ -s br/$n.cp ] && { cat bm.bin br/$n.cp > /tmp/qb.bin; h=/tmp/qb.bin; }; B0=$((1000000*r)) BM=$((4000000*r*r)) ./ex.sh b $n "${z#*|}" $h > br/log_$n 2>&1; done; done
