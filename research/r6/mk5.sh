#!/bin/bash
# mk5.sh : machine It for r6final2 with other sizes; the last step must have at most 22 bits (Mb + 16 + sa < 79)
cd /home/claude/r3/tracks/r6/lean/sm; echo $$ > mk5.pid
G=/home/claude/r3/r6final2/g8_I.txt; i=0
for Z in 54,56,56,50,40,28 60,62,62,54,44,30; do i=$((i+1))
  G8=$G KAP=1 DEL=1e-5 J0=.5 nice -n 10 ../s1/kxs $Z 0 3 $PWD/k_u$i.txt 2 > k_u$i.out 2>&1 || exit 1
  for sa in 20 21 22; do nice -n 10 ./pipem.sh k_u$i.txt $G It$i 20 $sa 40 > pipe_It$i.out 2>&1 && grep -q "violations 0 in 0" pipe_It$i.out && { echo "ok $i $Z sa $sa"; exit 0; }; done
done; echo none
