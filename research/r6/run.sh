#!/bin/bash
# run.sh log module... : detached, one after the other
cd /home/claude/r3/tracks/r6/lean/s1; export R5LOG=$PWD/log.txt; L=$1; shift
for m in "$@"; do python3 le6.py $m >> $L 2>&1 || { echo FAIL >> $L; exit 1; }; done; echo done >> $L
