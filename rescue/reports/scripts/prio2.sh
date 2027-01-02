#!/bin/bash
# our own jobs only. Session priority (scheduler autogroups): evaluation queues -5; generator of the stage C machines and short theory modules 0; the rest 19
set_ag(){ echo "$2" > /proc/$1/autogroup 2>/dev/null; }
while true; do
 P=$(pgrep -f 'research/r6/runall.py R7C' | head -1); G=none
 if [ -n "$P" ]; then G=$(cut -d' ' -f1 /proc/$P/autogroup 2>/dev/null); set_ag $P -5; fi
 for q in $(pgrep -f 'lean |runep.py|nanoda_bin|modexport|leanchecker|runC.sh'); do
  H=$(cut -d' ' -f1 /proc/$q/autogroup 2>/dev/null); [ -z "$H" ] && continue; [ "$H" = "$G" ] && continue
  if tr '\0' ' ' < /proc/$q/cmdline 2>/dev/null | grep -q '/tmp/[a-z0-9]*_'; then set_ag $q 0; continue; fi
  if [ -n "$G" ] && [ "$G" != none ]; then A=5; tr "\0" " " < /proc/$q/cmdline 2>/dev/null | grep -Eq "R8|R9|runep" && A=0; set_ag $q $A; else set_ag $q 0; fi
 done
 for q in $(pgrep -f 'kxs|cert6|runC.sh'); do set_ag $q 0; renice -n 0 -p $q >/dev/null 2>&1; done
 # after the end of the old queue the driver runep.py is the main queue
 if [ -z "$P" ]; then for q in $(pgrep -f 'research/r6/runep.py'); do set_ag $q -5; done; fi
 sleep 30
done
