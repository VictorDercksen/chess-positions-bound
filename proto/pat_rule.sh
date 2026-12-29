#!/bin/bash
# Inv, K (cap 5) by filtK, then ExactCheck DK by the Lean program on the positions left
T=$(mktemp -d); cat > $T/f; /home/claude/r3/tracks/joint/filtK 1 5 < $T/f > $T/k
paste -d'|' $T/k $T/f | awk -F'|' '$1==1{print $2}' > $T/ok
/home/claude/dc.sh --run proto/PatCompare.lean check ${DK:-3} < $T/ok > $T/l
awk -v L=$T/l '{if($1==1){getline r < L;print r}else print 0}' $T/k; rm -f $T/f $T/k $T/ok $T/l; rmdir $T
