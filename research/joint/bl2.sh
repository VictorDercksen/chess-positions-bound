BLIND=1 CK=.875 LUMP=.00002 ./jmainbl plain 1 0 5 .75 .75 .875 .90625 .90625 .953125 B2 2>&1 | tail -1
python3 blval.py
