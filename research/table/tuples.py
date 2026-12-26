import numpy as np,sys
J='/home/claude/r3/tracks/joint/out/'; tag=sys.argv[1] if len(sys.argv)>1 else 'B2'; D=sys.argv[2] if len(sys.argv)>2 else J
q=np.loadtxt(J+'p8_B5L.00002.txt',dtype=int); off=np.cumsum(np.r_[0,q[:,4]+1])
P=np.stack([np.fromfile(D+tag+'.%d.bin'%k).reshape(11,-1,16)[0,:,0] for k in range(64)]).sum(0); H={}
for i,(a,b,f,Tm,mm) in enumerate(q):
    for n in range(min(mm,Tm)+1):
        cap=min(38+f-2*a-2*b-n,16-a-b)
        if cap<0 or n>30: continue
        H[n,a,b,cap]=H.get((n,a,b,cap),0)+P[off[i]+n]
for k in sorted(H): print(*k,'%.17g'%H[k])
