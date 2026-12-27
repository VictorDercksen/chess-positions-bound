import sys
thr=[5,4,4,4,4,4,4,4,4],[7,6,6,6,6,6,6,6,6]
def fit(d,X=0):
    for k in range(2):
        x=d[20*k:20*k+20]
        if x[0]>1 or x[1]>1:return False
        for i in range(9):
            have=max(thr[k][i]+2,10+k-(i//3+1)-(i%3+1))+X
            if x[2+i]+x[0]+x[1]>have or x[11+i]>have-1:return False
    return True
E=[]
for l in open('e2.edges'):
    t=list(map(int,l.split()))
    if t[0]>>12==1 and t[1]>>12==1:E.append(t)
nm=lambda s:'abcdefgh'[s&7]+str((s>>3)+1)
def N(i):return nm(i>>6&63)+nm(i&63)
rev={};fw={}
for t in E:
    if fit(t[2:]):rev.setdefault(t[1],[]).append(t[0]);fw.setdefault(t[0],[]).append(t[1])
def cl(s,g):
    q=[s];S={s}
    for u in q:
        for w in g.get(u,()):
            if w not in S:S.add(w);q.append(w)
    return S
A=cl(4096+56,rev);B=cl(4096+7*64+63,fw);print(len(A),len(B),A&B)
for t in E:
    if t[0] in B and t[1] in A:
        d=t[2:];print(N(t[0]),N(t[1]),d[:20],d[20:])
print('path')
import heapq
adj={}
for t in E:adj.setdefault(t[0],[]).append((t[1],0 if fit(t[2:]) else (1 if fit(t[2:],1) else 3),t[2:]))
s=4096+7*64+63;D={s:0};P={};h=[(0,s)]
while h:
    d,u=heapq.heappop(h)
    if d>D[u]:continue
    for w,c,x in adj.get(u,()):
        if d+c<D.get(w,99):D[w]=d+c;P[w]=(u,x,c);heapq.heappush(h,(d+c,w))
g=4096+56;print(D.get(g))
while g!=s:
    u,x,c=P[g]
    print(N(u),'->',N(g),c,x if c else '');g=u
