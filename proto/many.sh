. /tmp/k2/env.sh
export MIMALLOC_PURGE_DELAY=0
run(){ # r f cap
 export KR=$1 KF=$2 KCAP=$3 KN=4 KB=120 KP=20 KLOG=/tmp/k2/log_$1_$2_$3.txt; rm -f $KLOG
 python3 /tmp/k2/lim.py $PWD/KMeasure.lean 4200000 > /tmp/k2/sq_$1_$2_$3.txt 2>&1
 grep -E "^total|KERNEL|KILL|error" /tmp/k2/sq_$1_$2_$3.txt | head -2 | sed "s/^/r$1 f$2 cap$3: /" >> /tmp/k2/many.txt; }
run 3 0 5; run 3 1 5; run 3 3 5; run 3 0 4; run 3 3 4
for r in 0 1 2; do for f in 0 1 2 3; do run $r $f 5; done; done
run 4 3 5
for r in 4 5 6 7; do lean --run KRun.lean $r 5 0123; done > /tmp/k2/all5.txt 2>&1
