# exact plain bound: value.py TAG TABLE shiftbits . Reads out/TAG.u.bin (residues mod 8 primes), CRT, sum of 4*P*c as an exact rational, rounded up.
import sys,numpy as np
from fractions import Fraction as Fr
tag,tab,SH=sys.argv[1],sys.argv[2],int(sys.argv[3])
PR=[281474976710597,281474976710591,281474976710567,281474976710563,281474976710509,281474976710491,281474976710467,281474976710423]
q=np.loadtxt('out/p8x_5L.00002.txt',dtype=int); off=np.cumsum(np.r_[0,q[:,4]+1]); R=off[-1]
acc=np.zeros((R,8),dtype=np.int64); P8=np.array(PR,dtype=np.int64)
for u in range(64):
    x=np.fromfile('out/%s.%d.bin'%(tag,u)).reshape(11,R,16)[0,:,:8]; assert (x==np.round(x)).all() and np.abs(x).max()<2**48; acc=(acc+x.astype(np.int64))%P8
M=1
for p in PR: M*=p
co=[M//p*pow(M//p,-1,p) for p in PR]
c={}
for l in open(tab):
    s=l.split(); c[tuple(map(int,s[:4]))]=int(s[4])
H={};top=0;tot=0
for i,(a,b,f,Tm,mm) in enumerate(q.tolist()):
    for n in range(0,mm+1):
        z=sum(int(r)*k for r,k in zip(acc[off[i]+n],co))*pow(2,SH,M)%M
        if not z: continue
        top=max(top,z); tot+=z
        if n>Tm: continue
        cap=min(38+f-2*a-2*b-n,16-a-b)
        if cap<0: continue
        k=(n,a,b,cap); H[k]=H.get(k,0)+z
s=sum(z*c[k] for k,z in H.items())
val=-((-4*s)//2**SH)
print('largest scaled coefficient 2^%.1f, modulus 2^%.1f; digit sum 2^%.1f'%(np.log2(float(top)),np.log2(float(M)),np.log2(float(tot))))
print('PLAIN, good shapes (exact integer, rounded up): %d = %.6e'%(val,val))
open('P_%s.txt'%tag,'w').write('\n'.join('%d %d %d %d %d'%(k+(z,)) for k,z in sorted(H.items()))+'\n')
for n in range(12,27): print(n,'%.3e'%(4*float(sum(z*c[k] for k,z in H.items() if k[0]==n))/2**SH),end=' ')
print()
