#!/bin/bash
# qk.sh modules : quick test of the elaboration only (kernel evaluations replaced by sorry), results in quick/, never used for anything else
exec 8>/tmp/r7q.lock; flock 8; cd /home/claude/wt-r7t;  . /home/claude/r3/tracks/tableT8/env.sh; Q=/home/claude/r3/tracks/tableT8/quick; export LEAN_PATH=$Q:$LEAN_PATH
for m in "$@"; do sed -e 's/by decide +kernel/sorry/g' ChessBound/$m.lean > $Q/ChessBound/$m.lean; /home/claude/r3/tracks/tableT8/gate.sh
 timeout 3000 nice -n 10 python3 /home/claude/r3/tracks/tableT8/tl2.py lean -R $Q -o $Q/ChessBound/$m.olean $Q/ChessBound/$m.lean 2>&1 | grep -v "declaration uses\|linter\|^$\|Hint\|apply\]" | cut -c1-600 | head -40 | sed "s#^exit#$m exit#" >> $Q/out; tail -1 $Q/out | grep -q "exit 0 " || break; done; echo FIN >> $Q/out
