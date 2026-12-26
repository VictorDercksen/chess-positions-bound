python3 bf2.py
g++ -O3 -march=native -std=c++20 jmainbl.cpp -o jmainbl 2>&1 | grep error
BLIND=1 CK=.875 LUMP=.00002 ./jmainbl plain 1 0 5 .75 .75 .875 .90625 .90625 .9375 B1 2>&1 | tail -1
