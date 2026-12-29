cd /home/claude/r3/tracks/tableT6
for m in R6TabTwo R6TabTy R6TabChkS R6TabChkA R6TabChkB R6TabChkQ R6TabTup R6TabEnd R6TabRowS R6TabRowA R6TabRowB R6TabRowQ R6Table; do r=$(./M.sh $m); echo "$m $r"; echo "$r" | grep -q "exit 0" || break; done > re.log
echo FIN >> re.log
