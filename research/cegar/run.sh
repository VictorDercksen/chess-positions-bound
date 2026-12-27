#!/bin/bash
# run.sh role outfile "names|all" hyps...   restartable: skips boards already in outfile
cd /home/claude/r3/tracks/cegar; ulimit -v 1000000
role=$1; out=$2; names=$3; shift 3
grep "^$role" boards.txt | while read -r _ n w h f p d c; do
 [[ "$names" == all || " $names " == *" $n "* ]] || continue
 grep -q "^$n macros" $out 2>/dev/null && continue
 timeout 3000 nice -n 15 ./${BIN:-cegar} $w $h $f $p $d $c $n "$@" >$out.tmp 2>>run.err && cat $out.tmp >> $out || { echo "FAIL $n"; cat $out.tmp; }
done
