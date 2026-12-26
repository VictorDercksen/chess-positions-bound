g++ -O3 -march=native -std=c++20 jmain.cpp -o jmainB && g++ -O3 -march=native -std=c++20 jmainmod.cpp -o jmainmod || exit
W=".53125 .53125 .75 .53125 .53125 .75"
for k in 1 7; do ./jmainB plain $k 0 4 $W ZA 10 11; MERGE=2 ./jmainB plain $k 0 4 $W ZB 10 11
python3 - <<'P'
import numpy as np,fit
c=fit.Cells(4);A,B=[fit.load(t,c.N,[10]) for t in ('ZA','ZB')];x=A[0]+A[1]+.5*A[2]+.5*A[3];y=B[0];i=(x>0);j=A[4]>0
print('two statuses: merged max rel',np.abs(y[i]/x[i]-1).max(),'knight',np.abs(B[4][j]/A[4][j]-1).max(),'empty',(B[1:4]==0).all(),(y>0).sum()==i.sum())
P
rm -f out/ZA.* out/ZB.*; done
PRIME=281474976710597 MERGE=2 ./jmainmod plain 1 0 4 $W ZC 10 11; rm -f out/ZC.*
