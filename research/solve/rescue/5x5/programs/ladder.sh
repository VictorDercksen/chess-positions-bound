#!/bin/bash
# ladder.sh side: growing work budgets; what one round settled is kept as hints for the next
s=$1; for LM in ${2:-0.03 0.1 0.3 1 3 10}; do echo "== LM $LM $(date +%T)" >> L_$s.txt; FORGET=1 ./solve5n $s ${3:-7} 120 $LM set_$s.txt lad_$s.bin >> O_$s.txt 2>> L_$s.txt && break; done
