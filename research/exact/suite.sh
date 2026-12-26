#!/bin/bash
cd /home/claude/r3/tracks/exact
ulimit -v 2000000
r(){ echo "start $9" >> suite.err; timeout 1500 nice ./macro2 "${@:1:7}" 2>>suite.err >> suite.txt || echo "FAIL ${7}" >> suite.txt; }
r 3 4 kr./p../.P./.KR R 0 0 t1
r 3 5 k.b/.p./.../.P./K.B B 0 0 t2
r 4 4 k..n/.p../..P./K..N N 0 0 t4
r 3 6 ..k/.p./.../.../P.P/..K R 1 0 t5
r 4 5 k..b/.p../..../..P./K..B B 0 0 a1
r 4 5 k..r/.p../..../..P./K..R R 0 0 a2
r 4 5 k..n/.p../..../..P./K..N N 0 0 a3
r 4 5 k..q/.p../..../..P./K..Q Q 0 0 a4
r 5 5 .k..r/..p../...../..P../.K..R R 0 1 c1
r 3 5 kbr/.p./.../.P./RBK BR 0 0 b1
r 3 5 k.b/ppp/.../PPP/B.K B 0 0 d1
r 3 5 kbn/pp./.../.PP/NBK N 0 0 d2
r 4 5 k..b/.pp./..../.PP./B..K B 0 0 d3
r 4 4 k..r/pp../..PP/R..K R 0 0 d4
r 4 6 k..b/.p../..../..../.P.P/B..K B 1 0 d5
r 4 6 k..r/.p../..../..../P.P./R..K R 1 0 d6
r 5 6 .k..r/..p../...../...../.P.P./.K..R R 1 1 c2
r 3 5 kbr/pp./.../.PP/RBK BR 0 0 d7
r 3 5 kbr/ppp/.../PPP/RBK R 0 0 d8
echo ALLDONE >> suite.txt
