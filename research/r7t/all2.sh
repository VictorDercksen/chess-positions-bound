#!/bin/bash
# all2.sh : restartable driver. Up to 3 passes over order.txt; a module is tried only if the .olean files of its imports exist; a failure does not stop the others.
# done.txt: finished modules, all.log: results, fail/NAME: output of the last failure. Ends with END (all done) or END OPEN n
exec 9>/tmp/r7t_bg.lock; flock 9
cd /home/claude/r3/tracks/tableT8; touch done.txt; mkdir -p fail; W=/home/claude/wt-r7t; O=$W/.lake/build/lib/lean/ChessBound
for pass in 1 2 3; do
 while read m; do grep -qx "$m" done.txt && continue
  ok=1; for i in $(sed -n 's/^import ChessBound\.//p' $W/ChessBound/$m.lean); do case $i in R8*) grep -qx "$i" done.txt || ok=0;; *) [ -e $O/$i.olean ] || ok=0;; esac; done
  [ $ok = 1 ] || continue
  for k in 1 2 3 4 5 6; do   # ended from outside (memory of the machine): again at once
   HD=40 WD=400 TO=20000 ./M.sh $m > fail/$m 2>&1 9>&-; l=$(tail -1 fail/$m); echo "$m $l $(date +%H:%M)" >> all.log
   case "$l" in *KILLED-MEM*) break;; "exit -9 "*) sleep 20;; *) break;; esac
  done
  case "$l" in "exit 0 "*) echo $m >> done.txt; [ $m = R8Tab ] || [ $m = R8ZTab ] && cp fail/$m axioms_$m.txt; rm fail/$m;; *) echo "FAILED $m (pass $pass)" >> all.log;; esac
 done < order.txt
done
n=$(grep -vxFf done.txt order.txt | wc -l); [ $n = 0 ] && echo END >> all.log || echo "END OPEN $n" >> all.log
