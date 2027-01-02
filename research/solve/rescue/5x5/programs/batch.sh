#!/bin/bash
# batch.sh prog LA -> total work, certificate size
t=0;n=0;o=0;z=0;a=$(date +%s);while IFS='|' read s p; do rm -f /tmp/bt$2.cp; r=$(LA=$2 BM=64000 ./$1 $s 6 ${TH:-120} 1000 /dev/null /tmp/bt$2.cp "$p" 2>/dev/null </dev/null); w=$(sed -n 's/.*work \([0-9]*\).*/\1/p' <<<"$r"); t=$((t+w)); n=$((n+1)); if grep -q SAFE <<<"$r"; then z=$((z+$(sed -n 's/.*closed: \([0-9]*\).*/\1/p' <<<"$r"))); else o=$((o+1)); fi; done < batch.txt; echo "$1 LA=$2 TH=${TH:-120}: $n positions, open $o, work $t, certificate $z, $(( $(date +%s)-a ))s"
