#!/bin/bash
# t.sh prog side depth pos [limit seconds]
a=$(date +%s); r=$(timeout ${5:-250} ./$1 $2 $3 ${TH:-120} 3e6 "$4" 2>&1 | grep -E 'SAFE|REFUTED|^limit' | tr '\n' ' '); echo "$1 $2 d$3 TH${TH:-120} LM${LM:-1} $(($(date +%s)-a))s ${r:-timeout}"
