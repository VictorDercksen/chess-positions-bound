paste -d' ' c1.txt fens.txt | awk '$1{print $2,$3,$4,$5}' > s01.fen; ./dump2 1 < s01.fen > samp_01.txt
timeout 100 python3 diag0.py
