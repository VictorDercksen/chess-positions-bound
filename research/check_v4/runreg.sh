#!/bin/bash
cd /home/claude/r3/tracks/check_v4; ulimit -v 1000000
r(){ f=$1; shift; [ -f t/$f.done ] || { nice -n 15 ./reg5 "$@" > $f.txt 2>&1; echo "exit $?" >> $f.txt; touch t/$f.done; }; }
r reg_k2 11 2 40 9 2e8
r reg_k3 2 3 25 9 5e8
r reg_k4 3 4 25 9 5e8
r reg_k5 4 5 10 9 6e8
touch t/regall.done
