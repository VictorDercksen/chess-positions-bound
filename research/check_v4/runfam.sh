#!/bin/bash
cd /home/claude/r3/tracks/check_v4; ulimit -v 1000000
fam(){ f=fam7_$1_$2.txt; grep -q END $f 2>/dev/null || nice -n 15 ./fam 7 $1 $2 > $f 2>&1; }
fam -1 -1
L=("0 0" "0 1" "0 2" "0 8" "1 1" "1 2" "1 4" "1 8" "1 32" "1 64" "1 256" "1 512" "1 1024" "1 2048" "2 2" "2 8" "2 64" "2 1024" "8 8" "8 64")
for p in "${L[@]}"; do set -- $p; [ -f t/w34_$1_$2.done ] || { nice -n 15 ./w34 $1 $2 > t/w34_$1_$2.txt 2>&1 && touch t/w34_$1_$2.done; }; done; touch t/w34.done
[ -f t/reg0.done ] || { nice -n 15 ./reg 1 2 25 9 1.5e8 > reg_2.txt 2>&1; touch t/reg0.done; }
fam 0 4
for p in "${L[@]}"; do set -- $p; [ -f t/mono_$1_$2.done ] || { nice -n 15 ./mono $1 $2 > t/mono_$1_$2.txt 2>&1 && touch t/mono_$1_$2.done; }; done; touch t/mono.done
for p in "0 0" "3 0" "1 0" "2 0"; do set -- $p; fam $1 $2; done
[ -f t/reg1.done ] || { nice -n 15 ./reg 2 3 12 9 9e8 > reg_3.txt 2>&1; touch t/reg1.done; }
[ -f t/reg2.done ] || { nice -n 15 ./reg 3 4 12 9 9e8 > reg_4.txt 2>&1; touch t/reg2.done; }
touch t/all2.done
