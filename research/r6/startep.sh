#!/bin/bash
# startep.sh : starts (or goes on with) the runs for en passant detached, unless they are running; pid in .lake/build/runep.pid. While the queue of wt-r6 runs: SLOTS=1.
cd /home/claude/wt-r6e; F=/home/claude/wt-r6e/.lake/build/runep.pid
for f in /home/claude/wt-r6/.lake/build/lib/lean/ChessBound/*.olean; do g=.lake/build/lib/lean/ChessBound/$(basename $f); [ -e $g ] || ln -sfn $f $g; done
P=$(cat $F 2>/dev/null); if [[ "$P" =~ ^[0-9]+$ ]] && tr '\0' ' ' </proc/$P/cmdline 2>/dev/null | grep -q 'research/r6/runep.py'; then echo "already running $P"; exit 1; fi
setsid nohup bash -c "echo \$\$ > $F; exec python3 research/r6/runep.py ${*:-E7All}" x > .lake/build/e7.out 2>&1 < /dev/null &
sleep 1; echo "pid $(cat $F)"
