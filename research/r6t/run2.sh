#!/bin/bash
# restartable: machines (kxs), S1 value (jm7m), integer machines (pipe), exact check (proto2); one process at a time
X=/home/claude/r3/tracks/tableT6/ex; R=/home/claude/r3/tracks/r6; O=/home/claude/r3/r6final2; mkdir -p $X/pipe2
export GT=1 DMIN=2 NO3=1; export WD6="$(tr '\n' ' ' < $X/w2.txt)"
for m in E I; do
 cd $R/lean/s1
 [ -f $X/F$m.kx.done ] || { G8=$O/g8_$m.txt KAP=1 DEL=1e-4 J0=.5 nice -n 10 ./kxs 160,170,170,150,130,70 0 3 $X/F$m.kx 2 > $X/F$m.kxout 2>&1 && echo 1 > $X/F$m.kx.done; }
 k=7; [ $m = I ] && k=56
 cd $R; [ -s $X/F$m.S1_4.bin ] || KDT=$k CMF=$X/F$m.kx nice -n 10 ./jm7m 4 $X/F$m.S1_4.bin 2>> $X/jm2.err
 cd $R/pipe; [ -f $X/pipe2/$m.done ] || { nice -n 10 python3 gen.py $X/F$m.kx $X/pipe2/m1_$m.txt 20 20 40 > $X/pipe2/$m.out 2>&1 && (cd $X/pipe2 && nice -n 10 python3 $R/pipe/u8g.py m1_$m.txt $O/g8_$m.txt >> $m.out 2>&1 && nice -n 10 $R/pipe/cert6 m1_$m.txt m2_$m.txt >> $m.out 2>&1 && nice -n 10 python3 $R/pipe/fin.py m2_$m.txt mach_$m.txt >> $m.out 2>&1 && cp mach_$m.txt $O/mach_$m.txt && cp u8.txt $O/u8_$m.txt && echo 1 > $m.done); }
done
echo FIN > $X/run2.fin
cd $X; for M in 0 2 1; do for n in 26 25 24 23 22 21 20 19; do grep -q "^MU $M n $n " proto2.log || nice -n 10 python3 proto2.py $M $n >> proto2.log 2>> proto2.err; done; done; echo FIN >> proto2.log
