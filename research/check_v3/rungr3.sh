#!/bin/bash
cd /home/claude/r3/tracks/check_v3; ulimit -v 1000000; while [ ! -f rungr2.done ]; do sleep 5; done
cp -n e3.edges e3.edges.0; for r in 3 1 2; do nice -n 15 ./gr2 3 x3.edges $r; done; cat e3.edges.0 x3.edges > e3.edges; touch rungr3.done
