# Independent check of m0.cpp: literal Rules.lean moves on 8x8, keep positions with 32 men and pawns at home, distinct positions per BFS level.
def sq(f,r):return 8*r+f if 0<=f<8 and 0<=r<8 else None
N8=[(1,2),(2,1),(-1,2),(-2,1),(1,-2),(2,-1),(-1,-2),(-2,-1)];R4=[(1,0),(-1,0),(0,1),(0,-1)];B4=[(1,1),(1,-1),(-1,1),(-1,-1)];K8=R4+B4
init='RNBQKBNR'+'P'*8+'.'*32+'p'*8+'rnbqkbnr'
def mk(c,k):return k if c else k.lower()
def isc(x,c):return x!='.' and x.isupper()==bool(c)
def att(b,c,s):
    f,r=s%8,s//8
    for d in N8:
        t=sq(f+d[0],r+d[1])
        if t is not None and b[t]==mk(c,'N'):return True
    for d in K8:
        i=1
        while True:
            t=sq(f+i*d[0],r+i*d[1])
            if t is None:break
            if b[t]!='.':
                if b[t] in(mk(c,'Q'),mk(c,'B' if d[0]*d[1] else 'R')) or(i==1 and b[t]==mk(c,'K')):return True
                break
            i+=1
    fw=1 if c else -1
    return any((t:=sq(f+dx,r-fw)) is not None and b[t]==mk(c,'P') for dx in(1,-1))
def moves(p):
    b,c,rt=p
    for s in range(64):
        if not isc(b[s],c):continue
        k=b[s].upper();f,r=s%8,s//8;T=[]
        if k=='P':continue  # leaves the set
        if k in'NK':T=[sq(f+d[0],r+d[1]) for d in(N8 if k=='N' else K8)]
        else:
            for d in{'R':R4,'B':B4,'Q':K8}[k]:
                i=1
                while (t:=sq(f+i*d[0],r+i*d[1])) is not None and b[t]=='.':T.append(t);i+=1
        for t in T:
            if t is None or b[t]!='.':continue
            n=list(b);n[t]=b[s];n[s]='.';n=''.join(n)
            if att(n,not c,n.index(mk(c,'K'))):continue
            nr=rt
            for bit,q in((1,(4,0)),(2,(4,7)),(4,(60,56)),(8,(60,63))):
                if s in q or t in q:nr&=~bit
            yield(n,not c,nr)
        if k=='K':
            for bit,sqs in((1,(1,2,3)),(2,(5,6)),(4,(57,58,59)),(8,(61,62))):
                if rt&bit and (bit<4)==bool(c):assert any(b[x]!='.' for x in sqs)
seen={(init,True,15)};cur=list(seen);L=[1]
for d in range(9):
    nx=[]
    for p in cur:
        for x in moves(p):
            if x not in seen:seen.add(x);nx.append(x)
    cur=nx;L.append(len(nx))
print(L)
