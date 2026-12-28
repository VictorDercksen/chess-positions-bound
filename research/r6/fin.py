# fin.py mach2.txt mach.txt : appends the functions before files 1 and 0 (exact states)
import sys,math
L=open(sys.argv[1]).read().split('\n'); L=[l for l in L if l]
sb,sa,Mb,ua=map(int,L[0].split()); LEN=[0,1,2,3,4,5,6,1,2,2]; Q=[0,1,2,3,4,5,6,7,8,13]
p=2; n=int(L[p]); p+=1+n
cnt={}
for d in range(7,1,-1): cnt[d]=int(L[p]); p+=1+10*cnt[d]
nA=int(L[p]); p+=1; A=[]
for l in L[p:p+nA]:
    x=list(map(int,l.split())); A.append(list(zip(x[1::2],x[2::2])))
L=L[:p+nA]
def rows(d):
    r=[]
    for l in open(f'/home/claude/r3/tracks/lean5/vals/rows{d}.txt'):
        q=l.rstrip('\n').split(';')[1:]; r.append([list(zip(*[iter(map(int,q[i].split()))]*2)) for i in Q])
    return r
R1=rows(1); mx=0; F=[]
for r in R1:
    f=[]
    for t in range(10):
        c={}
        for m,i in r[t]:
            for a,j in A[i]: c[j]=c.get(j,0)+m*a
        f.append(sorted(c.items())); mx=max(mx,(sum(c.values())+200)/2**LEN[t])
    F.append(f)
f1=math.ceil(math.log2(mx/2**sb)); print('f1 = 2^',f1); assert f1>=0
wr=lambda l:L.append(' '.join(map(str,l)))
wr([len(F),f1])
for f in F:
    for t in range(10):
        q=[(-((-v)>>f1),j) for j,v in f[t]]; assert sum(x for x,_ in q)<=2**(LEN[t]+sb); wr([len(q)]+[z for y in q for z in y])
R0=rows(0); assert len(R0)==1; wr([1])
for t in range(10): wr([len(R0[0][t])]+[z for m,i in R0[0][t] for z in (m<<sb,i)])
open(sys.argv[2],'w').write('\n'.join(L)+'\n')
