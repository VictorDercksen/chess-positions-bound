#!/bin/bash
# compile and report peak memory
/home/claude/r3/tracks/lowlean/lc.sh $1 ${2:-900} & p=$!; m=0; while kill -0 $p 2>/dev/null; do for q in $(pgrep -f "lean.*ChessBound/$1.lean"); do r=$(awk '/VmHWM/{print $2}' /proc/$q/status 2>/dev/null); [ -n "$r" ] && [ "$r" -gt "$m" ] && m=$r; done; sleep 0.3; done; wait $p; echo "exit $? peak MB $((m/1024))"
