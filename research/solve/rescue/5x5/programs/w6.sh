#!/bin/bash
sleep ${1:-590}; for s in w b; do tail -n ${2:-2} L6_$s.txt | sed 's/hinted.*//;s/fails.*//'; cat O6_$s.txt; done
