#!/bin/bash
# dep.sh OUT MODULE ROOT.. : list of the theorems below the roots; MODULE is imported
cd /home/claude/r3/tracks/nanoda7; . ./env.sh; o=$1; m=$2; shift 2
LIM=1400 nice -n 10 python3 /home/claude/wt-r6j/research/join/tl.py ./deps $o.tmp ChessBound.$m -- "$@" && mv $o.tmp $o
