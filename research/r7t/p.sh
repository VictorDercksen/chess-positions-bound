#!/bin/bash
# p.sh out modules : compile at once; my running lean process (only of this worktree) is stopped meanwhile, so there is one active process
. /home/claude/r3/tracks/tableT8/env.sh
out=/home/claude/r3/tracks/tableT8/$1; shift; : > $out
P=""; for p in $(pgrep -x lean); do [ "$(readlink /proc/$p/cwd)" = /home/claude/wt-r7t ] && P="$P $p"; done; [ -n "$P" ] && kill -STOP $P
cd /home/claude/wt-r7t
for m in "$@"; do timeout 3000 nice -n 10 python3 /home/claude/r3/tracks/tableT8/tl2.py lean -o .lake/build/lib/lean/ChessBound/$m.olean ChessBound/$m.lean 2>&1 | grep -v "libleanshared\|libc.so" | cut -c1-600 | head -60 | sed "s#^exit#$m exit#" >> $out; tail -1 $out | grep -q "exit 0 " || break; done
[ -n "$P" ] && kill -CONT $P
echo FIN >> $out
