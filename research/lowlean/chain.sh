#!/bin/bash
# chain.sh config eps files cap tries: generate, then compile everything
cd /home/claude/r3/tracks/lowlean; rm -f all.log; nice -n 10 python3 mk3.py "$@" > mk.log 2>&1 && ./all.sh
