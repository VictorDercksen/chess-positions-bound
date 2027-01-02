#!/bin/bash
# b14.sh DEP AX
t=0;o=0;z=0;a=$(date +%s%N);while IFS='|' read s p; do rm -f /tmp/bt$1$2.cp; r=$(TRUST=1 FOC=400000 OM=99 AX=$2 LA=200 BM=64000 ./solve17 $s $1 250 1000 /dev/null /tmp/bt$1$2.cp "$p" 2>/tmp/bt$1$2.err </dev/null); w=$(sed -n 's/.*work \([0-9]*\).*/\1/p' <<<"$r"); t=$((t+w)); if grep -q SAFE <<<"$r"; then z=$((z+$(sed -n 's/.*closed: \([0-9]*\).*/\1/p' <<<"$r"))); else o=$((o+1)); fi; done < batch.txt; echo "DEP $1 AX $2: open $o, work $t, set $z, $(( ($(date +%s%N)-a)/100000000 )) tenths of s"
