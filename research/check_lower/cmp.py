import collections
def ref(m,v,h):
    o=0
    for i in range(12):
        if m>>i&1:
            r,c=divmod(i,4);r=2-r if v else r;c=3-c if h else c;o|=1<<(4*r+c)
    return o
bad=set();seen=set();empty=set();full=collections.defaultdict(lambda:True)
for l in open('mywin.txt'):
    a=l.split();m,q,r,n,d,b=map(int,a[:6]);k=(m,d,b,q+r+n);seen.add(k)
    if a[6]=='0':empty.add(k);continue
    if a[8]!='11' or a[9]!='15':bad.add(k)
    if a[10][1]!='1':full[k]=False
mine={k for k in seen if k not in bad and k not in empty}
def table(fn):
    T={}
    for l in open(fn):
        a=l.split()
        T[a[0],a[1]]=set(tuple(map(int,x)) for x in a[2:]) if fn.endswith('b.txt') else None
    return T
G={}
for l in open('../lower/gc6b.txt'):
    a=l.split()
    if a[1]=='0':G[int(a[0])]={tuple(map(int,x)) for x in a[2:]}
print('author masks z=0',len(G),'my representatives',len({k[0] for k in seen}))
d1=d2=0;ex=[]
for m in G:
    for h in(0,1):
        c=min(ref(m,v,g) for v in(0,1) for g in(0,1))
    # map m to c
    for v in(0,1):
        for g in(0,1):
            if ref(m,v,g)==c:
                tr={(b,a,o) if g else (a,b,o) for a,b,o in G[m]};break
        else:continue
        break
    my={(d,b,o) for mm,d,b,o in mine if mm==c}
    A=tr-my;B=my-tr;A={x for x in A if (c,)+x not in empty}
    d1+=len(A);d2+=len(B)
    if A:ex.append((m,c,sorted(A)))
    if B and len(ex)<0:print(m,sorted(B))
print('passes only in author table (nonempty)',d1,ex[:5],'passes only in mine',d2)
if d2:
    print([ (m,sorted({(d,b,o) for mm,d,b,o in mine if mm==m}-G[m])) for m in G if m==min(ref(m,v,g) for v in(0,1) for g in(0,1)) and {(d,b,o) for mm,d,b,o in mine if mm==m}-G[m]][:8])
# comp5: complete triples a,b<=3, <=5 men
dd=[0,0]
for l in open('../lower/comp5.txt'):
    a=l.split();m=int(a[0])
    if bin(m).count('1')>4:continue
    T={tuple(map(int,x)) for x in a[1:]}
    M={(d,b,o) for (mm,d,b,o) in seen if mm==m and d<=3 and b<=3 and d+b+o<=5 and full[(mm,d,b,o)] and (mm,d,b,o) not in empty}
    X={t for t in T if (m,)+t not in empty}
    dd[0]+=len(X-M);dd[1]+=len(M-X)
    if m==0:print('free window complete: author',len(T),'mine',len(M),sorted(M-T),sorted(T-M))
print('comp5 only author',dd[0],'only mine',dd[1],'(the author closes monotonically)')
