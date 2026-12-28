#!/bin/bash
cd /home/claude/r3/tracks/v4/cnt; nice -n 15 ./node8 2 0 1 >> node2.log 2>&1; touch node2.done
