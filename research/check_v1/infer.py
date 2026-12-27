# infer the direction order of the L line from: boxes disjoint, C0 disjoint from boxes, limits <= ray length
import itertools
D={'N':(0,1),'S':(0,-1),'E':(1,0),'W':(-1,0),'NE':(1,1),'NW':(-1,1),'SE':(1,-1),'SW':(-1,-1)}
def ray(s,d):
    f,r=s&7,s>>3;o=[]
    while 1:
        f+=d[0];r+=d[1]
        if not(0<=f<8 and 0<=r<8):return o
        o.append(r*8+f)
C=[];
for l in open('../lower/classV1.txt'):
    t=l.split()
    if t[0]=='CLASS':C.append([int(x) for x in t[1:]])
    elif t[0]=='L':C[-1].append([int(x) for x in t[1:]])
ok=[]
R={(s,d):ray(s,D[d]) for s in range(64) for d in D}
for p in itertools.permutations(D):
    good=True
    for a,b,o,m,A,L in C:
        i=0;bx=[]
        for k in(a,b):
            B=set()
            for d in p:
                r=R[k,d]
                if r:
                    if L[i]>len(r):good=False;break
                    B|=set(r[:L[i]]);i+=1
            if not good:break
            bx.append(B)
        if not good:break
        if bx[0]&bx[1] or any(m>>s&1 for s in bx[0]|bx[1]):good=False;break
    if good:ok.append(p)
print(len(ok));print(ok[:10])
