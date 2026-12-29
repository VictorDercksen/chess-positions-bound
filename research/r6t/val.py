import numpy as np,sys
O='/home/claude/r3/r6final2/'; KG=[0,2,2,5,5,5]; tot=0
for m,ds in (('E',(0,1,2)),('I',(3,4,5))):
    fac={tuple(map(int,l.split()[:3])):int(l.split()[3])/2**20 for l in open(O+f'factors_{m}.txt')}
    T=float(open(f'F{m}.kx').readline().split()[1]); P=np.fromfile(f'F{m}.S1_4.bin').reshape(6,6,31)
    v=4*T*sum(fac[KG[a],d,n]*P[a,d,n] for a in range(6) for d in ds for n in range(27)); tot+=v; print(m,'%.5e'%v)
print('S1 distance 4 %.5e'%tot)
