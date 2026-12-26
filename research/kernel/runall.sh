cd /home/claude/r3/tracks/kernel
step(){ out=$1; shift; [ -f $out ] && return; "$@" $out.tmp && mv $out.tmp $out; }
step pK_3.txt ./bins plain 17 20 19 20 1 5
[ -f res_pK.txt ] || { python3 combine.py pK > r.tmp && mv r.tmp res_pK.txt; }
for a in "2 1" "2 0" "1 2" "0 2" "1 1" "1 0" "0 1" "0 0"; do set -- $a; step A$1$2.bin ./lettab $1 $2; done
step ex_0.txt ./bins extra 15 20 17 20 1 5
[ -f res_ex.txt ] || { python3 combine.py ex 0 > r.tmp && mv r.tmp res_ex.txt; }
i=0; for w in "15 20 17 20" "15 20 19 20" "17 20 17 20" "17 20 19 20"; do step p0_$i.txt ./bins plain0 $w 1 5; i=$((i+1)); done
[ -f res_p0.txt ] || { python3 combine.py p0 > r.tmp && mv r.tmp res_p0.txt; }
echo ALLDONE
