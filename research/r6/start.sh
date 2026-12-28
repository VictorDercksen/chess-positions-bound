#!/bin/bash
# start.sh : starts (or goes on with) all runs detached, unless they are running; pid in .lake/build/runall.pid
cd /home/claude/wt-r6
P=$(cat /home/claude/wt-r6/.lake/build/runall.pid 2>/dev/null); if [[ "$P" =~ ^[0-9]+$ ]] && tr '\0' ' ' </proc/$P/cmdline 2>/dev/null | grep -q 'research/r6/runall.py'; then echo "already running $P"; exit 1; fi
setsid nohup bash -c 'echo $$ > /home/claude/wt-r6/.lake/build/runall.pid; exec python3 research/r6/runall.py $(python3 research/r6/order.py)' x > .lake/build/r7.out 2>&1 < /dev/null &
sleep 1; echo "pid $(cat /home/claude/wt-r6/.lake/build/runall.pid)"
