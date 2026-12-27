#!/bin/bash
cd /home/claude/r3/tracks/check_v3; ulimit -v 1000000; while [ ! -f rungr.done ]; do sleep 5; done
for i in $(seq 0 149 4467); do [ -f cl_$i.done ] && continue; nice -n 15 ./sk ${1:-60} 7 $i $((i+149)) 3 > skt.txt; rm -f zs_$i.txt; nice -n 15 ./cl 2 zs_$i.txt < skt.txt > cl_$i.txt && touch cl_$i.done; done; touch runcl.done
