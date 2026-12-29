#!/bin/bash
# start.sh STAGE [wait] : STAGE A (count7), B (count8, R8Final), C (countC, R9Final): links the finished modules, final theorem, list of theorems, plan, nanoda, closing.
# Restartable. Runs accepted for one stage are used again for the next one (same theorems, compared by hash in ledger.py; runs named in skip.txt are left out).
# setsid nohup ./start.sh B wait >> logs/start_B.log 2>&1 &      wait: first waits until the module of the count is compiled
cd /home/claude/r3/tracks/nanoda7 || exit 1; [ -e stop ] && { echo 'file stop is there: checker runs are paused by the coordinator; remove it to start'; exit 1; }
J=/home/claude/wt-r6j; S=$1; O=$J/.lake/build/lib/lean/ChessBound
read -r MO TH CM HY <<< "$(python3 $J/research/join/mkfinal.py $S --names)"; [ -n "$HY" ] || { echo "stage A, B or C"; exit 1; }
exec 9>start.lock; flock -n 9 || { echo "already running"; exit 0; }
link() { python3 $J/research/join/link.py 20; }
merge() { for b in r6 r6e r7t; do git -C $J merge-base --is-ancestor $b r6j || git -C $J merge --no-edit $b || return 1; done; }
merge || exit 1; link
if [ "$2" = wait ]; then until [ -e $O/$CM.olean ]; do sleep 300; merge || exit 1; link > /dev/null; done; fi
[ -e $O/$CM.olean ] || { echo "$CM is not compiled"; exit 1; }
set -e
date '+%F %T'
if ! [ -e $O/$MO.olean ]; then
  for m in R7Cert R7Hy $([ $S != A ] && echo R8Hy) $([ $S = C ] && echo R9Hy); do $J/research/join/c.sh $m; done   # always again: their imports can have changed
  python3 $J/research/join/mkfinal.py $S; $J/research/join/c.sh $MO
  git -C $J add ChessBound/$MO.lean ChessBound.lean; git -C $J commit -qm "$TH: final theorem" || true
fi
[ -e logs/final_$S.txt ] || ./dep.sh logs/final_$S.txt $MO Chess.$TH
[ -e plan_$S.json ] || { python3 plan.py logs/final_$S.txt; mv plan.json plan_$S.json; }
set +e
PLAN=plan_$S.json python3 drive.py Chess.$TH
cat closing_$TH.txt
