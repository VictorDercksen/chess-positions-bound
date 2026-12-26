g++ -O3 -march=native -std=c++20 jmain.cpp -o jmainB && g++ -O3 -march=native -std=c++20 jmainmod.cpp -o jmainmod || exit
W=".53125 .53125 .75 .53125 .53125 .75"
./jmainB plain 1 0 4 $W ZA 28 29; MERGE=1 ./jmainB plain 1 0 4 $W ZB 28 29; MERGE=1 PRIME=281474976710597 ./jmainmod plain 1 0 4 $W ZC 28 29
python3 - <<'P'
import numpy as np,fit
c=fit.Cells(4);A,B,C=[fit.load(t,c.N,[28]) for t in ('ZA','ZB','ZC')];x=A[0]+A[1]+.5*A[2]+.5*A[3]+18/64*A[4];y=B[0];i=(x>0)
print('nonzero',i.sum(),(y>0).sum(),'merged against separate statuses, max rel',np.abs(y[i]/x[i]-1).max(),'others empty',(B[1:]==0).all(),'log2 max cell of the unit',np.log2(y.max()))
P
rm -f out/ZA.* out/ZB.* out/ZC.*
