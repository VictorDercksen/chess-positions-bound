#!/bin/bash
cd /home/claude/r3/tracks/r6/lean/s1; X=/home/claude/r3/tracks/tableT6/ex
export GT=1 DMIN=2 NO3=1
for t in mE2 mI1; do
 [ -f $X/$t.kx.done ] || { G8=$X/$t.g8 KAP=1 DEL=1e-4 J0=.5 nice -n 10 ./kxs 160,170,170,150,130,70 0 3 $X/$t.kx 2 > $X/$t.kxout 2>&1 && echo 1 > $X/$t.kx.done; }
 k=7; [ $t = mI1 ] && k=56
 (cd /home/claude/r3/tracks/r6; KDT=$k CMF=$X/$t.kx nice -n 10 ./jm7m 4 $X/$t.S1_4.bin 2>> $X/jm.err)
done; echo FIN > $X/kxs.fin
