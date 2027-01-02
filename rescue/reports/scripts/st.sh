#!/bin/bash
date; cd /home/claude/wt-r6; tail -1 .lake/build/r7.log | cut -c1-100; python3 research/r6/prog.py 2>&1 | head -1 | cut -c1-120
cd /home/claude/wt-r6e; for l in .lake/build/r8.log .lake/build/r9.log .lake/build/ep.log .lake/build/e7.log .lake/build/super9.log; do [ -f $l ] && { echo "$l: $(tail -1 $l | cut -c1-110)"; }; done
grep -c 'rc 0' $(ls -t .lake/build/*.log | head -2 | grep -v super) /dev/null
echo "tables: $(wc -l < /home/claude/r3/tracks/tableT8/done.txt) $(tail -1 /home/claude/r3/tracks/tableT8/all.log)"
free -m | sed -n 2p; df -h / | tail -1; pgrep -af 'runall.py|runep.py|prio|super9|all2.sh|runC.sh|kxs|cert6' | cut -c1-60
