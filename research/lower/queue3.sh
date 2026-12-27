#!/bin/bash
cd /home/claude/r3/tracks/lower
nice ./links classD_final.txt 3 > links.log 2>&1
nice ./count2 classD_final.txt order.txt x 1 > count2.log 2>&1
