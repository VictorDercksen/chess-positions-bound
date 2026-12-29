#!/bin/bash
# t.sh out modules : one after the other until a failure, results in out
cd /home/claude/r3/tracks/tableT8; o=$1; shift; : > $o; for m in "$@"; do HD=60 ./M.sh $m 2>&1 | sed "s#^exit#$m exit#" >> $o; tail -1 $o | grep -q "exit 0 " || break; done; echo FIN >> $o
