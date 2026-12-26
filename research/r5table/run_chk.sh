#!/bin/bash
# compiles the generated modules one after the other, skips those that are done
cd /home/claude/wt-r5t
for x in $(seq -f R5TablePD%g 0 7) R5TablePD $(seq -f R5TableC%g 0 30); do
  o=.lake/build/lib/lean/ChessBound/$x.olean
  [ -f $o ] && [ $o -nt ChessBound/$x.lean ] && continue
  while [ "$(free -m | awk 'NR==2{print $7}')" -lt 3000 ]; do sleep 5; done
  r=$(/home/claude/r3/tracks/tableT/M.sh $x | tail -3); echo "$x $r"
  echo "$r" | grep -q "exit 0" || { rm -f $o; exit 1; }
  sleep 1
done
echo ALLDONE
