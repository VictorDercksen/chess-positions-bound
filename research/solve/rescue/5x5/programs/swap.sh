#!/bin/bash
# swap.sh OLD NEW TAG BUDGET : save live state of OLD, restart with NEW from merged state
for s in w b; do p=$(pgrep -f "$1 $s"); sed "s#/tmp/live_$s#/tmp/lvv_$s#" /tmp/g_$s.gdb > /tmp/h_$s.gdb; rm -f /tmp/lvv_$s.bin; timeout 250 gdb -p $p -batch -x /tmp/h_$s.gdb > /tmp/gdb_$s.log 2>&1; ls -la /tmp/lvv_$s.bin | cut -c20-; done
for s in w b; do [ -s /tmp/lvv_$s.bin ] || { echo "no live state for $s"; exit 1; }; done
pkill -x $1; sleep 1; pkill -x stockfish; sleep 1
for s in w b; do cp /tmp/lvv_$s.bin base_$s.new; f=$(ls -t *_$s.bin | grep -E '^(ne|base)_' | tr '\n' ' '); cat live8_$s.bin $( [ -f base_$s.bin ] && echo base_$s.bin ) base_$s.new > run_$s.bin; mv base_$s.new base_$s.bin; mv L6_$s.txt L6_${s}_$3.txt
[ $s = w ] && r="rnbqk/ppppp/P4/1PPPP/RNBQK b" || r="rnbqk/ppppp/5/PPPPP/RNBQK w"; (AX=2 FOC=400000 TRUST=1 OM=16 OT=40 LA=200 nohup ./$2 $s 4 250 $4 fin_$s.txt run_$s.bin "$r" > O6_$s.txt 2> L6_$s.txt &); done
