"""for each class: directed path to a stuck-free node; smallest possible maximum of stuck squares; steps with kni(a2)&nbr(b) or kni(b)&nbr(a2) nonempty are not used"""
import collections
exec(open('graph.py').read().split("free={n")[0])
kn=lambda s:{y*8+x for x in range(8) for y in range(8) if sorted((abs(x-s%8),abs(y-s//8)))==[1,2]}
nb=lambda s:{y*8+x for x in range(8) for y in range(8) if max(abs(x-s%8),abs(y-s//8))==1}
nm=lambda s:'abcdefgh'[s%8]+str(s//8+1)
G=collections.defaultdict(list)  # node -> [(node2, who, s1, s2)]
for l in open('steps.txt'):
    a,a2,b,*T,s1,s2=map(int,l.split())
    if kn(a2)&nb(b) or kn(b)&nb(a2): continue
    c1,c2=bin(s1).count('1'),bin(s2).count('1')
    for g in range(8):
        A,A2,B=sy(a,g),sy(a2,g),sy(b,g);G[(A,B)].append(((A2,B),0,c1,c2));G[(B,A)].append(((B,A2),1,c1,c2))
st=collections.defaultdict(lambda:99)
for n in G:
    for m,w,c1,c2 in G[n]: st[n]=min(st[n],c1);st[m]=min(st[m],c2)
fr={n for n in st if st[n]==0}
def best(n):
    if n in fr: return (0,[])
    import heapq
    h=[(0,0,n,())];seen={}
    while h:
        mx,ln,u,p=heapq.heappop(h)
        if u in seen: continue
        seen[u]=1
        if u in fr: return mx,p
        for m,w,c1,c2 in G[u]:
            if m not in seen: heapq.heappush(h,(max(mx,c1),ln+1,m,p+((w,c1,c2),)))
    return None
if __name__=='__main__':
    can=lambda n: min(min((sy(n[0],g),sy(n[1],g)),(sy(n[1],g),sy(n[0],g))) for g in range(8))
    # component of free nodes
    adj=collections.defaultdict(set)
    RFx={}
    def reach(n):
        S={n};q=[n]
        for u in q:
            for m,_,_,_ in G[u]:
                if m not in S:S.add(m);q.append(m)
        return S
    comp=set();fl=sorted(fr);par={n:n for n in fr}
    def f(x):
        while par[x]!=x:x=par[x]
        return x
    for n in fl:
        for m in reach(n)&fr: par[f(m)]=f(n)
    print('free nodes',len(fr),'components',collections.Counter(f(n) for n in fr).most_common(4),'hub in',f((0,56))if (0,56) in fr else None)
    out=collections.defaultdict(set)
    for n in N:
        r=best(n);out[can(n)].add(None if r is None else (r[0],len(r[1]),''.join('%d:%d>%d '%z for z in r[1])))
    for k,v in sorted(out.items()): print(nm(k[0])+nm(k[1]),'free' if k in fr else '',v)
