# leantime.sh FILE : seconds with and without the theorems
. /home/claude/wt-r3/proto/env.sh >/dev/null 2>&1; export MIMALLOC_PURGE_DELAY=0; cd /home/claude/r3/tracks/table/lean
sed 's/^theorem.*//' $1.lean > $1n.lean; for f in $1n $1; do s=$(date +%s.%N); timeout 100 lean $f.lean 2>&1 | cut -c1-300 | head -5; echo "$f $(echo "$(date +%s.%N) - $s" | bc) s"; done
