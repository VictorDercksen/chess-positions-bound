#!/bin/bash
# L.sh file.lean [out] : compile with memory limit
. /home/claude/r3/tracks/tableT6/env.sh
f=$1; o=${2:-${f%.lean}.olean}
flock /tmp/r6t.lock timeout ${TO:-3000} nice -n 10 python3 /home/claude/r3/tracks/tableT/tl.py lean -o $o $f 2>&1 | grep -v "libleanshared\|libc.so" | cut -c1-${WD:-600} | head -${HD:-60}
