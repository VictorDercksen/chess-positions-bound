import numpy as np,sys,glob
R=np.dtype([('i','<i4',9),('c','<f8',9)])
KIND=[0,0,1,2,3,4,5,6,7,8,9]
cells=np.loadtxt('out/cells.txt',dtype=int)
def table1(Tb,k,w,ring): # one-term table c(m,E)=max W/weight
    C=np.zeros((16,9)); q=Tb[Tb['i'][:,0]==k]
    if ring: q=q[q['i'][:,4]==0]
    i=q['i']; p=w[0]**(i[:,4]+i[:,5])*w[1]**i[:,6]*w[2]**i[:,7]
    for m in range(16):
        s=i[:,1]==m
        if s.any(): C[m]=(q['c'][s]/p[s][:,None]).max(0)
    return C
def comb(A,B,a,b,f,m,d): # sum over excess pairs; A,B cumulative tables
    cap=40+f-(2+a+b+m+d)-a-b; t=np.zeros(len(a)); An=A[m];Bn=B[d];n=np.arange(len(a))
    for e in range(9):
        l=np.minimum(8-b,cap-e); ok=(e<=8-a)&(l>=0)
        t+=np.where(ok,(An[:,e]-(An[:,e-1] if e else 0))*Bn[n,np.maximum(l,0)],0)
    return t
def polys(tag,units=None):
    fs=sorted(glob.glob('out/%s.*.bin'%tag)); 
    if units is not None: fs=['out/%s.%d.bin'%(tag,u) for u in units]
    return sum(np.fromfile(x).reshape(11,-1) for x in fs),len(fs)
def bound(tag,wD,wM,ring,units=None,tabM='wtab2.bin',tabD='wtab2.bin',S=None):
    if S is None: S,n=polys(tag,units)
    TM=np.fromfile(tabM,dtype=R); TD=np.fromfile(tabD,dtype=R)
    a,b,f,m,d,v=cells.T; v=v>0; B=table1(TD,0,wD,False); out=[]
    for st in range(11):
        A=table1(TM,KIND[st],wM,ring); out.append((S[st]*v*comb(A,B,a,b,f,m,d)).sum())
    return np.array(out)
if __name__=='__main__':
    wD=(.5333,.5269,.7657);wM=(.5419,.5301,.7615)
    x=bound('L1a',wD,wM,True); print('L1 plain bound, all four symmetric copies: %.5e'%(4*x.sum()),(4*x).round(-40))
