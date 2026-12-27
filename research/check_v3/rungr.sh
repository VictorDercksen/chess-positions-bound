#!/bin/bash
cd /home/claude/r3/tracks/check_v3; ulimit -v 1000000
for f in 0 1 2 3; do [ -f e$f.done ] || { nice -n 15 ./gr $f e$f > e$f.log && touch e$f.done; }; done; touch rungr.done
