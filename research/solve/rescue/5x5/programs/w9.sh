#!/bin/bash
sleep ${1:-590}; for s in w b; do echo "$s: settled $(grep -h ' settled' L6_$s.txt | sed 's/.*root \(.*\) settled.*/\1/' | sort -u | wc -l)/7; $(tail -n1 L6_$s.txt | sed 's/fails.*//')"; cat O6_$s.txt; done
