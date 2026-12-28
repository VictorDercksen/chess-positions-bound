#!/bin/bash
cd /home/claude/r3/tracks/v4/lem; for x in 0 3 1 2; do [ -f l3_$x.txt ] || { nice -n 15 ./l3 $x > l3_$x.tmp && mv l3_$x.tmp l3_$x.txt; }; done
touch runl3.done
