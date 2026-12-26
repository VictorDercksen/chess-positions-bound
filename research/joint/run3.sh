python3 dumptab.py K1_11 5 .5138,.5111,.7525 .5026,.5022,.7634
g++ -O2 -march=native -std=c++20 mcf.cpp -o mcf && ./mcf 1 1 < s1.fen > mcf.txt; python3 cmpf.py
