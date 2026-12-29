#!/bin/bash
# restart.sh : ends my driver all.sh (and its running module) and starts it again with the present order.txt
cd /home/claude/r3/tracks/tableT8
for p in $(pgrep -f "tableT8/all2?.sh|^/bin/bash ./all2?.sh"); do [ "$(readlink /proc/$p/cwd)" = "$PWD" ] || [ "$(readlink /proc/$p/cwd)" = /home/claude/wt-r7t ] && kill $p; done
for p in $(pgrep -x lean); do [ "$(readlink /proc/$p/cwd)" = /home/claude/wt-r7t ] && kill $p; done; sleep 1
[ -s all.log ] && cat all.log >> hist.log && : > all.log
setsid nohup ./all2.sh >/dev/null 2>&1 &
