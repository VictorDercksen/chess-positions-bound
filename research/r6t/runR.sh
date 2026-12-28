#!/bin/bash
# compiles the modules of mods.txt one after the other, restartable (skips modules newer than their source)
cd /home/claude/r3/tracks/tableT6; D=/home/claude/wt-r6t
for m in $(cat mods.txt); do
  if [ "$D/.lake/build/lib/lean/ChessBound/$m.olean" -nt "$D/ChessBound/$m.lean" ]; then continue; fi
  r=$(LIM=2800 ./M.sh $m); echo "$m $r" >> runR.log; echo "$r" | grep -q "exit 0" || { echo STOP >> runR.log; exit 1; }
done; echo ALLDONE >> runR.log
