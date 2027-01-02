#!/bin/bash
sleep ${1:-570}; date; for b in r3 r5t; do echo "$b: $(git -C /home/claude/wt-$b log --oneline -1 | cut -c1-200)"; done
sed -n '/^## State/,$p' /home/claude/r3/LEAN_R5T.md | tail -6 | cut -c1-250; tail -4 /home/claude/r3/LEAN_R5.md | cut -c1-300; ls /home/claude/wt-r3/.lake/build/lib/lean/ChessBound 2>/dev/null | grep -c 'R5Sq.*olean$'; tail -2 /home/claude/r3/tracks/lower/REPORT.md | cut -c1-300; free -m | awk 'NR==2{print "free",$7}'
