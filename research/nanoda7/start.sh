#!/bin/bash
# start.sh : after the last run of the squares: final theorem, list of theorems, plan, nanoda, closing. Restartable.
# setsid nohup ./start.sh >> logs/start.log 2>&1 &
# start.sh wait : first waits until R7Count is compiled in wt-r6 and its driver has ended
cd /home/claude/r3/tracks/nanoda7 || exit 1; [ -e stop ] && { echo 'file stop is there: checker runs are paused by the coordinator; remove it to start'; exit 1; }; J=/home/claude/wt-r6j; W=/home/claude/wt-r6
exec 9>start.lock; flock -n 9 || { echo "already running"; exit 0; }
if [ "$1" = wait ]; then while :; do
  P=$(cat $W/.lake/build/runall.pid 2>/dev/null); [ -e $W/.lake/build/lib/lean/ChessBound/R7Count.olean ] && ! [ -d /proc/$P ] && break; sleep 60; done; fi
set -e
date '+%F %T'
if ! git -C $J merge-base --is-ancestor r6 r6j; then git -C $J merge --no-edit r6; fi
python3 $J/research/join/link.py 30
O=$J/.lake/build/lib/lean/ChessBound
[ -e $O/R7Count.olean ] || { echo "R7Count is not compiled"; exit 1; }
if ! [ -e $O/LinesMain.olean ]; then
  for m in R7Cert R7Hy; do [ -e $O/$m.olean ] || $J/research/join/c.sh $m; done
  python3 $J/research/join/mkfinal.py
  $J/research/join/c.sh LinesMain
  git -C $J add ChessBound/LinesMain.lean ChessBound.lean; git -C $J commit -qm "reachable_card_lines: final theorem" || true
fi
[ -e logs/final.txt ] || ./dep.sh logs/final.txt Chess.reachable_card_lines
[ -e final.plan ] || { python3 plan.py logs/final.txt; touch final.plan; }
set +e
python3 drive.py Chess.reachable_card_lines
cat closing.txt
