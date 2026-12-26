#!/bin/bash
cd /home/claude/r3/tracks/exact
ulimit -v 2000000
r(){ timeout $T ./$B "${@:1:7}" 2>>suite.err >> suite.txt || echo "FAIL ${7}" >> suite.txt; }
T=1500 B=macro2
r 4 4 k..r/pp../..PP/R..K R 0 0 d4
r 4 6 r..k/.p../..../..../P.P./...K R 1 0 d6
r 5 6 .k..r/..p../...../...../.P.../.K... R 1 1 c2
r 4 5 k..b/.pp./..../.PP./B..K B 0 0 d3
export CAGE=1; B=macro3
r 3 5 k.b/.p./.../.P./K.B B 0 0 t2cage
r 4 5 k..b/.p../..../..P./K..B B 0 0 a1cage
r 4 4 k..n/.p../..P./K..N N 0 0 t4cage
r 3 5 kbr/.p./.../.P./RBK BR 0 0 b1cage
r 3 5 k.b/ppp/.../PPP/B.K B 0 0 d1cage
r 4 5 k..b/.pp./..../.PP./B..K B 0 0 d3cage
unset CAGE
python3 nmacro.py > nmacro.txt 2>&1
./m0 > m0.txt 2>&1
B=macro2
r 4 6 k..b/.p../..../..../.P.P/B..K B 1 0 d5
r 3 5 kbr/.p./.../.PP/RBK BR 0 0 d7
echo ALLDONE >> suite.txt
