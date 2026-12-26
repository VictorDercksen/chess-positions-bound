W=".53125 .53125 .75 .53125 .53125 .75"
LUMP=.0005 MERGE=2 ./jmainB plain 1 0 5 $W V2 2>&1 | tail -1
LUMP=.0005 MERGE=1 ./jmainB plain 1 0 5 $W V1 2>&1 | tail -1
LUMP=.0005 ./jmainB plain 1 0 5 $W V5 2>&1 | tail -1
