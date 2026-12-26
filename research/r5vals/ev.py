#!/usr/bin/env python3
# ev.py: values of the evaluation of all pairs, the same arithmetic as in the Lean modules; writes v_F_R.txt
import sys,math
D='/home/claude/r3/tracks/lean5/vals/'
sys.set_int_max_str_digits(0)
W=176;R=8*W
def cl(t,i): return ((i>>t)&1)==0
def mask(t): return sum(((1<<W)-1)<<(W*i) for i in range(320) if (cl(t,i) if t<3 else i%8==0))
rep=[sum(1<<(W*j) for j in range(8*r)) for r in range(41)]
M=[mask(t) for t in range(4)]
rows=[]
for d in range(8):
    rs=[]
    for l in open(D+f'rows{d}.txt').read().split('\n'):
        p=l.split(';'); q=[]
        for x in p[1:]:
            y=list(map(int,x.split())); q.append(list(zip(y[::2],y[1::2])))
        while len(q)<28: q.append([])
        rs.append((int(p[0]),q))
    rows.append(rs)
top=[int(x) for x in open(D+'top.txt').read().split('\n')]
cells={};ew={}
for l in open(D+'cells.txt').read().split('\n'):
    if l[0]=='E':
        a=l.split(); ew[tuple(map(int,a[1:5]))]=int(a[5])
    else:
        h,*c=l.split(';'); h=list(map(int,h.split()[1:]))
        cells[tuple(h[:5])]=(h[5],h[6],[tuple(map(int,x.split())) for x in c])
def op(c,a,b,x):
    k,t,e,o,w,pw=c
    if k==0:
        y=a+(a>>(R-3)) if (e,o)==(1,8) else (a*((e<<R)+o))>>R
        return y+e*b if pw else y
    m=M[t];h=W<<t
    if k in(1,2):
        y=e*a+(((a&m)*(o+(w<<h)))>>R)
        if k==2: b=x
        return y+(b&m)*(e*(1+(1<<h))) if pw else y
    if k in(3,4):
        y=e*a+(((a&m)*o+((a>>h)&m)*w)>>R)
        if k==4: b=x
        return y+e*((b&m)+((b>>h)&m)) if pw else y
    if k==5: return a
    if k==6: return (a&m)*(1+(1<<h))
    if k==7: return (a&m)+((a>>h)&m)
    return ((a>>W)&M[3])<<W
def run(cs,S,X):
    if not cs: return S
    c=cs[0]; v=run(cs[1:],S,X)
    ux=c[0] in(2,4); ub=(c[0] in(0,1,3)) and c[5]
    n=len(v)-1 if ub or ux else len(v)
    if ux: return [op(c,v[j],0,run(cs[1:],X[j],None)[0] if j<len(X) else 0) for j in range(n)]
    return [op(c,v[j],v[j+1] if j+1<len(v) else 0,0) for j in range(n)]
def step(d,cell,V,mr):
    kg,s,cs=cell
    sp=any(c[0] in(2,4) for c in cs); u=5-mr
    hi=rep[40]*((1<<(W-s))-1); rp=[rep[r]*((1<<s)-1) for r in range(41)]
    # used cells only as deep as needed
    out=[]
    for r,q in rows[d]:
        sm=lambda l: sum(V[t] if m==1 else m*V[t] for m,t in l)
        S=[sm(l) for l in q[:7]]
        if kg: S=[((a>>(7*W))&M[3])*(1+(1<<W)) for a in S]
        X=None
        if sp:
            # X[j][t]: j below, t above
            X=[]
            for j in range(mr+1):
                o=7+sum(6-i for i in range(j)); X.append([sm(q[o+t]) for t in range(u+1)])
        y=run(cs,S,X)[0]
        if kg: y=((y&M[3])+((y>>W)&M[3]))<<(7*W)
        out.append(((y+rp[r])>>s)&hi)
    return out
def square(F,Rk):
    V={8:(top,0)};v=top;e=0
    for d in range(7,2,-1):
        c=cells[F,Rk,100,0,d]; v=step(d,c,v,Rk); e+=c[1]; V[d]=(v,e)
    vals=[];tot=0
    for df in range(4):
        for dr in range(8):
            if (F,Rk,df,dr) not in ew: vals.append(0); continue
            v,e=V[df+3]
            for d in range(df+2,-1,-1):
                c=cells[F,Rk,df,dr,d]; v=step(d,c,v,Rk); e+=c[1]
            z=sum((v[0]>>(W*i))&((1<<W)-1) for i in range(8)); vals.append(z)
            E=ew[F,Rk,df,dr]; c=-((-(z<<e))//(E<<24)); tot+=c>>88
    return vals,tot
if __name__=='__main__':
    for a in sys.argv[1:]:
        F,Rk=int(a[0]),int(a[1]); v,t=square(F,Rk)
        open(D+f'v_{F}{Rk}.txt','w').write(' '.join(map(str,v))+'\n%d\n'%t); print(a,min(x for x in v if x),'%.10e'%t,flush=True)
