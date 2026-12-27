#!/bin/bash
# Restartable: runs with a record in runs/ are skipped; a failed run is noted in runs/NAME.json.failed and not repeated.
# Start: setsid nohup ./driver.sh >> logs/driver.log 2>&1 &
cd /home/claude/r3/tracks/nanoda
exec 9>driver.lock; flock -n 9 || { echo "already running"; exit 0; }
A=$(cat squares.txt)
one() { # NAME args
  local n=$1; shift
  [ -e runs/$n.json ] || [ -e runs/$n.json.failed ] && return
  # room on the disk: at least 7 GB free
  while [ $(df --output=avail -BG /home | tail -1 | tr -dc 0-9) -lt 7 ]; do sleep 60; done
  # memory: other jobs go first
  while [ $(awk '/MemAvailable/{print int($2/1024)}' /proc/meminfo) -lt 2300 ]; do sleep 20; done
  echo "$(date '+%F %T') start $n"
  python3 run.py $n 2450 -- "$@"
  echo "$(date '+%F %T') end $n exit $?"
}
while read -r n rest; do [ -n "$n" ] && one $n $rest; done < plan.txt
echo "$(date '+%F %T') plan finished"
python3 -I ledger.py close Chess.reachable_card_joint runs/*.json > closing.txt 2>&1
tail -5 closing.txt
