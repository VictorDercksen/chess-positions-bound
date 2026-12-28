#!/bin/bash
cd /home/claude/r3/tracks/v4/lem; true
[ -f l8.txt ] || { nice -n 15 ./l8 > l8.tmp && mv l8.tmp l8.txt; }
[ -f w34_6.txt ] || { nice -n 15 ./w34 6 6 > w34_6.tmp && mv w34_6.tmp w34_6.txt; }
touch runl4.done
