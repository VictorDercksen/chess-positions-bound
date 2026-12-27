#!/bin/bash
cd /home/claude/r3/tracks/cegar
while [ ! -f q9.done ]; do sleep 3; done
./q8.sh > q8.log 2>&1
./q10.sh > q10.log 2>&1
