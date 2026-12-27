#!/bin/bash
cd /home/claude/r3/tracks/check_v3; ulimit -v 1000000; while [ ! -f runcl.done ]; do sleep 5; done
cp -n e2.edges e2.edges.0; cp -n e0.edges e0.edges.0; nice -n 15 ./gr2 2 x2.edges 1; nice -n 15 ./gr2 0 x0.edges 1;  nice -n 15 ./gr2 0 x0.edges 3; cat e2.edges.0 x2.edges > e2.edges; cat e0.edges.0 x0.edges > e0.edges; touch rungr2.done
