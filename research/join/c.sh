#!/bin/bash
# c.sh MODULE : compiles one module of this worktree (own .olean, never through a link), private memory at most 1400 MB
cd /home/claude/wt-r6j; export PATH=/home/claude/toolchain/lean-4.37.1-linux/bin:$PATH LEAN_PATH=.lake/build/lib/lean MIMALLOC_PURGE_DELAY=0
O=.lake/build/lib/lean/ChessBound/$1.olean
export LIM=${LIM:-1400}; nice -n 10 python3 research/join/tl.py lean -o $O.tmp ChessBound/$1.lean && mv -T $O.tmp $O
