#!/bin/bash
# logical AND, filters run one after another
t=$(mktemp -d);cat > $t/in;i=0;for c in "$@";do $c < $t/in > $t/o$i;i=$((i+1));done;paste -d' ' $t/o* | awk '{r=1;for(i=1;i<=NF;i++)if($i!="1")r=0;print r}';rm -r $t
