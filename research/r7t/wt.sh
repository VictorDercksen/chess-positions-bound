#!/bin/bash
# wt.sh out seconds : wait and show
for i in $(seq ${2:-110}); do grep -q "^FIN" /home/claude/r3/tracks/tableT8/$1 && break; sleep 1; done; grep -v "[0-9]ms$" /home/claude/r3/tracks/tableT8/$1 | cut -c1-${3:-260} | head -${4:-50}
