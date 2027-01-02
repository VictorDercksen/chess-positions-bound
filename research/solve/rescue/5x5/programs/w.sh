#!/bin/bash
sleep ${1:-595}; for s in w b; do grep '^[0-9=]' L_$s.txt | tail -n1 | sed 's/hinted.*edges [0-9]*//'; pkill -USR1 -f "solve5n $s"; done; sleep 2; for s in w b; do tac L_$s.txt | sed '/current line/q' | tac | grep '  #' | head -5 | cut -c1-80; cat O_$s.txt; done
