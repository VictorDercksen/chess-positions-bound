#!/bin/bash
# L.sh file.lean [out] : compile with memory limit
. /home/claude/r3/tracks/tableT8/env.sh
f=$1; o=${2:-${f%.lean}.olean}
exec 8>/tmp/r7t.lock; flock 8; [ -n "$NOGATE" ] || /home/claude/r3/tracks/tableT8/gate.sh
 timeout ${TO:-3000} nice -n 10 python3 /home/claude/r3/tracks/tableT8/tl2.py lean -o $o $f 2>&1 | grep -v "libleanshared\|libc.so" | cut -c1-${WD:-600} | head -${HD:-60}
