#!/bin/bash
# restartable: counts every configuration of ord8.txt that is not yet in count8_all.log, one call per configuration
cd /home/claude/r3/tracks/lower
for c in $(cat ord8.txt); do grep -q "^$c " count8_all.log && continue; echo $c > one.txt; nice -n 15 ./count8 classV1.txt one.txt x 1 > one.log && cat one.log >> count8_all.log; done
echo "# all done" >> count8_all.log
