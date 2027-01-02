#!/bin/bash
# wait until a milestone: new commit on r5/r5s/r3, or a report grows by 25 lines, or 9.5 minutes
st(){ git -C /home/claude/chess-positions-bound for-each-ref --format='%(objectname:short) %(refname:short)' refs/heads/r5 refs/heads/r5s refs/heads/r3; }
ln(){ cat /home/claude/r3/LEAN_R5.md /home/claude/r3/LEAN_R5S.md /home/claude/r3/tracks/{lower,table}/REPORT.md 2>/dev/null | wc -l; }
a=$(st); l=$(ln); for i in $(seq 1 56); do n=$(ln); [ $((n-l)) -gt 25 ] && break; sleep 10; done
date; st; for b in r5 r5s; do git -C /home/claude/chess-positions-bound log --oneline -3 $b -- 2>/dev/null | sed "s/^/$b: /"; done
for f in LEAN_R5.md LEAN_R5S.md tracks/lower/REPORT.md tracks/table/REPORT.md; do echo "$(wc -l < /home/claude/r3/$f) $f"; done; free -m | awk "NR==2{print \"free MB\",\$7}"
