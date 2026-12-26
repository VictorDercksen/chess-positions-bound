# Tables for the Lean files: X(word class, l, r), word classes, automaton with witness vectors.
import sys
INF=3
# edges 0 none,1 WR,2 WL,3 BR,4 BL,5 many. crossing t in 1..4
cost=[0,1,1,1,1,2]
def plus(e,t): return t if e==0 else 5
def code(s):
    n=1
    for c in s: n=2*n+(c=='W')
    return n
words=[''];
for n in range(6): words+= [w+c for w in words if len(w)==n for c in 'WB']
X={(w,l,r):(0 if 5 in(l,r) else INF) for w in words for l in range(6) for r in range(6)}
from collections import deque
X[('WB',0,0)]=0; q=deque([('WB',0,0)])+deque(k for k in X if X[k]==0 and k!=('WB',0,0))
def relax(k,v):
    if v<X[k]: X[k]=v;q.append(k)
WR,WL,BR,BL=1,2,3,4
while q:
    w,l,r=q.popleft();v=X[(w,l,r)];n=len(w)
    if v>=INF: continue
    for i in range(n):
        d=w[:i]+w[i+1:];W=w[i]=='W'
        if (i==n-1 and W) or (i==0 and not W): relax((d,l,r),v)
        if (W and 'B' not in w[i:]) or (not W and 'W' not in w[:i]): relax((d,l,r),v)
        relax((d,l,r),v+1)
        relax((d,l,plus(r,WR if W else BR)),v); relax((d,plus(l,WL if W else BL),r),v)
        f=w[:i]+('B' if W else 'W')+w[i+1:]
        relax((f,plus(l,BR if W else WR),r),v); relax((f,l,plus(r,BL if W else WL)),v)
    for c in 'WB':
        L=WR if c=='W' else BR; R=WL if c=='W' else BL
        relax((w,plus(l,L),r),v);relax((w,l,plus(r,R)),v)
        if n<6:
            for i in range(n+1):
                f=w[:i]+c+w[i:]; relax((f,plus(l,L),r),v);relax((f,l,plus(r,R)),v)
rows={}
cls={}
for w in sorted(words,key=code):
    row=tuple(X[(w,l,r)] for l in range(6) for r in range(6))
    cls[code(w)]=rows.setdefault(row,len(rows))
rep=list(rows)
clsN=sum(c<<(4*k) for k,c in cls.items())
XN=sum(v<<(2*(c*36+j)) for c,row in enumerate(rep) for j,v in enumerate(row))
if __name__=='__main__':
    print(len(rep),sorted(set(X.values())))
    print('cls',hex(clsN));print('X',hex(XN))
