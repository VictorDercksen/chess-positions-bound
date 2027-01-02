#!/bin/bash
# commits finished archives (names listed in pack.log) one by one and pushes each commit
cd /home/claude/wt-rescue; G="git -c core.compression=0 -c pack.window=0"; touch /tmp/pushed.txt
echo r6-S1-row0 >> /tmp/pushed.txt
while true; do
 for n in $(awk '/parts/{print $1}' /tmp/pack.log); do grep -qx $n /tmp/pushed.txt && continue
  d=rescue/olean; ls $d/$n.tar.xz.part* >/dev/null 2>&1 || d=rescue/archives
  $G add -f $d/$n.tar.xz.part* && $G commit -qm "Rescue: $n" && for k in 1 2 3; do timeout 900 $G push origin rescue/count >> /tmp/push.out 2>&1 && { echo $n >> /tmp/pushed.txt; echo "$n pushed $(date +%H:%M)" >> /tmp/push.log; break; } || { echo "push $n failed $k" >> /tmp/push.log; sleep 10; }; done
  grep -qx $n /tmp/pushed.txt || { echo "STOP at $n" >> /tmp/push.log; exit 1; }
 done
 grep -q ALLDONE /tmp/pack.log && [ $(awk '/parts/{print $1}' /tmp/pack.log | sort -u | wc -l) = $(sort -u /tmp/pushed.txt | wc -l) ] && { echo ALLPUSHED >> /tmp/push.log; exit; }
 sleep 10
done
