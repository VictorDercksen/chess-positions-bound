#!/bin/bash
sleep ${1:-595}; for f in $(ls -t br/*.e | head -${2:-2}); do echo "$f: $(tail -n1 $f | cut -c1-150)"; done; cat $(ls -t br/log_* | head -3) 2>/dev/null | tail -n 6
