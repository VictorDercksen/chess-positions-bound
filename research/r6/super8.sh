#!/bin/bash
# super8.sh : keeps the driver runep.py going for stage B; ends the queue of wt-r6 before the old S2 modules (replaced by R8P*), when S1 and castling are done;
# then compiles R7Cas and gives both processes to runep.py. pid in .lake/build/super8.pid. Ends when runep.py reports that everything is done.
A=/home/claude/wt-r6; E=/home/claude/wt-r6e; LE=$E/.lake/build; LA=$A/.lake/build; T="R8CF2L R8CJ2L R8P44t2 R8P77t5 E7CPAll E7CPtAll R8CF2All R8CJ2All R8All E7All"
echo $$ > $LE/super8.pid; say(){ echo "$(date '+%F %T') $*" >> $LE/super8.log; }
alive(){ local p=$(cat $1 2>/dev/null); [[ "$p" =~ ^[0-9]+$ ]] && tr '\0' ' ' </proc/$p/cmdline 2>/dev/null | grep -q "$2"; }
left(){ cd $A; python3 research/r6/runall.py -n $(cd ChessBound; ls R7S[0-9]*.lean R7Ca[0-9]*.lean | sed 's/.lean//') | awk 'NR==1{print $1}'; }
say start
while true; do
  if alive $LA/runall.pid research/r6/runall.py; then S=1
    if [ ! -e $LE/s1done ] && [ "$(left)" = 0 ]; then say "S1 and castling done, stopping the queue before the old S2"; touch $LE/s1done $LA/r7.stop; fi
  else S=2
    if [ -e $LE/s1done ] && [ ! -e $LE/casdone ]; then say "R7Cas"; cd $A; rm -f $LA/r7.stop
      setsid nohup bash -c "echo \$\$ > $LA/runall.pid; exec python3 research/r6/runall.py R7Cas" x > $LA/r7.out 2>&1 < /dev/null & touch $LE/casdone; sleep 5; continue; fi
  fi
  if [ $S = 1 ]; then :   # memory: runep.py waits until S1 is done
  elif ! alive $LE/runep.pid research/r6/runep.py; then
    cd $E; n=$(python3 research/r6/runep.py -n $T | awk 'NR==1{print $1}')
    [ "$n" = 0 ] && { say "all done"; break; }
    say "runep.py with $S process(es), $n modules"; SLOTS=$S research/r6/startep.sh $T >> $LE/super8.log 2>&1; echo $S > $LE/slots
  elif [ $S = 2 ] && [ "$(cat $LE/slots 2>/dev/null)" = 1 ]; then say "runep.py gets both processes"; touch $LE/e7.stop
  fi
  sleep 30
done
