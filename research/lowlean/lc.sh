#!/bin/bash
# compile one module: lc.sh LowStep
cd /home/claude/wt-low; export LEAN_PATH=$PWD/.lake/build/lib/lean
O=.lake/build/lib/lean/ChessBound/$1
exec nice -n 10 timeout ${2:-900} /home/claude/toolchain/lean-4.37.1-linux/bin/lean -M 3000 -R . -o $O.olean -i $O.ilean ChessBound/$1.lean
