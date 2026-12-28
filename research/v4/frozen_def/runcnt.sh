#!/bin/bash
# count, restartable: runcnt.sh k first last : lines first..last of chunks.txt; finished chunks are lines of ../cnt/count14_<k>.txt; stop with touch ../cnt/stopcount
cd /home/claude/r3/tracks/v4/frozen_def; k=$1; O=../cnt/count14_$k.txt; touch $O; ulimit -v 2500000
sed -n "$2,$3p" chunks.txt | while read a b; do [ -e ../cnt/stopcount ] && exit; grep -q "^$k $a $b 0 " $O || nice -n 15 ./cnt14 $k $a $b $O >> ../cnt/count14_$k.log 2>&1; done
