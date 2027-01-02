import numpy as np,sys,os;D=os.path.dirname(os.path.abspath(__file__))
def rows(f,S):
    X=[];y=[]
    for L in open(f):
        p=L.split()
        if len(p)!=4 or p[1]!=S: continue
        b=p[0] if S=='w' else '/'.join(r.swapcase() for r in p[0].split('/')[::-1])
        c=[b.count(k) for k in 'PNBRQpnbrq']
        g=[]
        for r in b.split('/')[::-1]:
            q=[]
            for h in r: q+=['.']*int(h) if h.isdigit() else [h]
            g.append(q)
        # g[rank][file]
        bw=sum(1 for r in range(4) for f in range(5) if g[r][f]=='P' and g[r+1][f]!='.')
        bb=sum(1 for r in range(1,5) for f in range(5) if g[r][f]=='p' and g[r-1][f]!='.')
        advw=sum(r for r in range(5) for f in range(5) if g[r][f]=='P'); advb=sum(4-r for r in range(5) for f in range(5) if g[r][f]=='p')
        def mob(col):
            m=0
            for r in range(5):
                for f in range(5):
                    k=g[r][f]
                    if k=='.' or k.isupper()!=col: continue
                    K=k.upper()
                    if K=='P': continue
                    D={'N':[(1,2),(2,1),(-1,2),(-2,1),(1,-2),(2,-1),(-1,-2),(-2,-1)],'B':[(1,1),(1,-1),(-1,1),(-1,-1)],'R':[(1,0),(0,1),(-1,0),(0,-1)]}.get(K,[(1,1),(1,-1),(-1,1),(-1,-1),(1,0),(0,1),(-1,0),(0,-1)])
                    for a,d in D:
                        for t in range(1,2 if K in 'NK' else 5):
                            R,F=r+a*t,f+d*t
                            if not(0<=R<5 and 0<=F<5): break
                            z=g[R][F]
                            if z!='.' and z.isupper()==col: break
                            m+=1
                            if z!='.': break
            return m
        X.append(c+[bw,bb,advw,advb,mob(True),mob(False)]);y.append(np.log2(float(p[3])))
    return np.array(X,float),np.array(y)
A,a=rows(D+'/cost_b.txt','b');B,b=rows(D+'/cost_w.txt','w')
X=np.vstack([A,B]);y=np.r_[a,b];n=len(y);print(n,'mean log2',y.mean(),'sd',y.std())
rng=np.random.default_rng(1);p=rng.permutation(n);tr,te=p[:n*4//5],p[n*4//5:]
Z=np.c_[X,np.ones(n)];w,*_=np.linalg.lstsq(Z[tr],y[tr],rcond=None);r=1-((Z[te]@w-y[te])**2).mean()/y[te].var();print('R2',round(r,3))
for k,v in zip('SP SN SB SR SQ OP ON OB OR OQ Sblocked Oblocked Sadv Oadv Smob Omob c'.split(),w):print(k,round(v,3),end='  ')
print()
