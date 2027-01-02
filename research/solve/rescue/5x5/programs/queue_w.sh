#!/bin/bash
# waits for bxa3, then b3, then c3; each branch in its own process
while pgrep -f "br/w_bxa3.txt" >/dev/null; do sleep 20; done
cat live8_w.bin base_w.bin base2_w.bin > /tmp/wq.bin
for z in "w_b3|kqbnr/ppp1p/3pP/PPPP1/KQBNR w" "w_c3|rnbqk/pp1pp/P1p2/1PPPP/RNBQK w"; do BM=40000000 B0=4000000 ./ex.sh w ${z%%|*} "${z#*|}" /tmp/wq.bin > br/log_${z%%|*} 2>&1; done
