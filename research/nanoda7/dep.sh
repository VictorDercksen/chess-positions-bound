#!/bin/bash
# dep.sh OUT ROOT.. : list of the theorems below the roots; imports: R7Hy, R7Asm and all compiled modules of the runs
cd /home/claude/r3/tracks/nanoda7; . ./env.sh; o=$1; shift
M=$(ls $LEAN_PATH/ChessBound | grep -E "^R7(S|P|Ca)[0-9]|^R7(Cas|Count|Sq..)\.olean|^LinesMain" | sed 's/.olean//; s/^/ChessBound./')
[ $# = 0 ] && set -- Chess.R7.hy M:ChessBound.R7Asm $(echo $M | tr ' ' '\n' | sed 's/^/M:/')
LIM=1400 nice -n 10 python3 /home/claude/wt-r6j/research/join/tl.py ./deps $o.tmp ChessBound.R7Hy ChessBound.R7Asm $M -- "$@" && mv $o.tmp $o
