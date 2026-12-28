#!/bin/bash
# native.sh : library with the numbers for the generated modules (optional, faster); writes .lake/build/lib/libR7Native.so
cd /home/claude/wt-r6; export PATH=/home/claude/toolchain/lean-4.37.1-linux/bin:$PATH LEAN_PATH=.lake/build/lib/lean; T=$(mktemp -d)
lean -o .lake/build/lib/lean/ChessBound/R7Native.olean -c $T/n.c ChessBound/R7Native.lean && leanc -shared -O3 -DLEAN_EXPORTING -fPIC -o .lake/build/lib/libR7Native.so $T/n.c; rm -r $T; ls -la .lake/build/lib/libR7Native.so
