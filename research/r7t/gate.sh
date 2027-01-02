#!/bin/bash
# waits until MemAvailable is above 3.5 GB (three readings)
k=0; while [ $k -lt 3 ]; do m=$(awk '/MemAvail/{print $2}' /proc/meminfo); [ $m -gt 3500000 ] && k=$((k+1)) || k=0; sleep 2; done
