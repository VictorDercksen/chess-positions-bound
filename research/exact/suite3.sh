#!/bin/bash
cd /home/claude/r3/tracks/exact
ulimit -v 2000000
export CAGE=1
r(){ timeout 1500 ./macro3 "${@:1:7}" 2>>suite.err >> suite3.txt || echo "FAIL ${7}" >> suite3.txt; }
r 3 5 k.b/.p./.../.P./K.B B 0 0 t2cage
r 4 5 k..b/.p../..../..P./K..B B 0 0 a1cage
r 4 4 k..n/.p../..P./K..N N 0 0 t4cage
r 4 5 k..b/.pp./..../.PP./B..K B 0 0 d3cage
r 4 6 k..b/.p../..../..../.P.P/B..K B 1 0 d5cage
r 3 5 k.b/ppp/.../PPP/B.K B 0 0 d1cage
unset CAGE
./m0 > m0.txt 2>&1
python3 naive_m0.py > naive_m0.txt 2>&1
python3 nmacro.py > nmacro.txt 2>&1
python3 rand64.py > rand64.txt 2>&1
echo ALLDONE >> suite3.txt
