#!/bin/bash
# super9.sh : replaces super8.sh. Queue of wt-r6: S1 and castling only (no R7P*, the old S2), then R7Cas. runep.py works on the targets in research/r6/targets.txt,
# with one process while the queue of wt-r6 runs, then with two. A change of targets.txt restarts runep.py after its running modules. pid in .lake/build/super9.pid; does not end.
A=/home/claude/wt-r6; E=/home/claude/wt-r6e; LE=$E/.lake/build; LA=$A/.lake/build; TF=$E/research/r6/targets.txt
echo $$ > $LE/super9.pid; say(){ echo "$(date '+%F %T') $*" >> $LE/super9.log; }
alive(){ local p=$(cat $1 2>/dev/null); [[ "$p" =~ ^[0-9]+$ ]] && tr '\0' ' ' </proc/$p/cmdline 2>/dev/null | grep -q "$2"; }
S1L="$(cd $A/ChessBound; ls R7S[0-9]*.lean R7Ca[0-9]*.lean | sed 's/.lean//' | tr '\n' ' ')"
left(){ cd $A; python3 research/r6/runall.py -n $* | awk 'NR==1{print $1}'; }
queue(){ cd $A; rm -f $LA/r7.stop; setsid nohup bash -c "echo \$\$ > $LA/runall.pid; exec python3 research/r6/runall.py $*" x > $LA/r7.out 2>&1 < /dev/null & sleep 5; }
say start
# machines of stage C: taken over when the design side has written them; with both of them the main runs and the assembly become targets
machines(){ local D=/home/claude/r3/r7data/stagec z m u
  for z in I3 E3; do m=$D/mach_$z.txt; u=$D/u8_$z.txt
    [ -e $LE/$z.taken ] && continue
    # frozen: both files are in the list of checksums with the right sums
    [ -s $m ] && [ -s $u ] && grep -q "^$(md5sum < $m | cut -d' ' -f1) .*mach_$z.txt" $D/MD5 && grep -q "^$(md5sum < $u | cut -d' ' -f1) .*u8_$z.txt" $D/MD5 || continue
    cp $m $E/research/r6/m13_$z.txt; cp $u $E/research/r6/u8_$z.txt
    if (cd $E/research/r6 && python3 m13.py $z) >> $LE/super9.log 2>&1; then touch $LE/$z.taken; echo " R9C${z}All" >> $TF; say "machine $z taken over: $(head -1 $m)"
      [ -e $LE/I3.taken ] && [ -e $LE/E3.taken ] && { echo " R9All R9Final" >> $TF; say "main runs of stage C are targets"; }
    else say "machine $z: m13.py failed"; touch $LE/$z.taken; fi
  done; }
while true; do
  machines
  if alive $LA/runall.pid research/r6/runall.py; then S=1
  elif [ ! -e $LE/s1done ]; then
    if [ "$(left $S1L)" = 0 ]; then say "S1 and castling done"; touch $LE/s1done; continue; fi
    say "queue of wt-r6: $(left $S1L) modules"; queue $S1L; continue
  elif [ ! -e $LE/casdone ]; then
    if [ "$(left R7Cas)" = 0 ]; then say "R7Cas done"; touch $LE/casdone; continue; fi
    say "R7Cas"; queue R7Cas; continue
  else S=2; fi
  H="$S $(md5sum < $TF)"
  if alive $LE/runep.pid research/r6/runep.py; then
    [ "$H" = "$(cat $LE/super9.run 2>/dev/null)" ] || { [ -e $LE/e7.stop ] || { say "runep.py stops after its modules (new targets or slots)"; touch $LE/e7.stop; }; }
  else
    cd $E; T=$(tr '\n' ' ' < $TF); n=$(python3 research/r6/runep.py -n $T | awk 'NR==1{print $1}')
    [ -z "$n" ] && { say "ERROR: runep.py -n fails for the targets"; sleep 60; continue; }
    if [ "$n" = 0 ]; then [ "$n" = "$(cat $LE/super9.n 2>/dev/null)" ] || say "targets done ($n)"; echo "$n" > $LE/super9.n; sleep 60; continue; fi
    echo "$n" > $LE/super9.n; say "runep.py with $S process(es), $n modules"; echo "$H" > $LE/super9.run; SLOTS=$S research/r6/startep.sh $T >> $LE/super9.log 2>&1
  fi
  sleep 30
done
