from math import comb,log2
cm={};wd={}
for l in open('cmwd.txt'):
    s=l.split(); (cm if s[0]=='M' else wd)[int(s[1]),int(s[2])]=list(map(int,s[3:]))
print('max bits',max(max(x) for x in cm.values()).bit_length(),max(max(x) for x in wd.values()).bit_length(), max(sum(x) for x in wd.values()).bit_length())
idx=lambda o,g,h:o*45+g*9+h
V=[(v//45,v//9%5,v%9) for v in range(225)];sz=[sum(v) for v in V]
def ent(v):
    o,g,h=V[v]
    return [(comb(o,x)*comb(g,y)*comb(h,z),idx(x,y,z),o-x+g-y+h-z) for x in range(o+1) for y in range(g+1) for z in range(h+1)]
# P2,P3,mono
bad=[0,0,0,0]
for F in range(16):
    for v in range(225):
        o,g,h=V[v]
        for f,(q,mx) in enumerate(((o,4),(g,4),(h,8))):
            if q<mx:
                w=v+(45,9,1)[f]
                for e in range(9):
                    up=lambda t:t[F+1,v][e] if F<15 else 0
                    bad[0]+=wd[F,w][e]>up(wd); bad[1]+=cm[F,w][e]>up(cm)
        for e in range(8): bad[2]+=cm[F,v][e]>cm[F,v][e+1]
print('viol',bad)
nzPM={}
for v in range(225):
    for w,i,s in ent(v):
        for F in range(16):
            for E in range(9):
                if cm[F,i][E]: nzPM.setdefault((v,E),set()).add((s,F))
tot=0;mx=0
for m in range(31):
    for v in range(225):
        if m+sz[v]>30: continue
        for E in range(9):
            c=sum(1 for (s,F) in nzPM.get((v,E),()) if s+m-F>=0 and s+m-F<=15+16)
            tot+=c
print('products',tot)
tab={}
for l in open('../lean5/tabA1.txt'):
    s=l.split(); tab[tuple(map(int,s[:4]))]=int(s[4])
print('cmax bits',max(tab.values()).bit_length())
tu={}
al=0
for n in range(31):
    for a in range(9):
        for b in range(9):
            for f in range(min(a,b)+1):
                c0=38+f-2*a-2*b-n
                if c0<0 or n+a+b>30: continue
                al+=1
                tu.setdefault((n,a,b,min(c0,16-a-b)),[]).append(f)
print('tuples',al,len(tu), 'terms',sum(min(8-b,c)+1 for (n,a,b,c) in tu), 'row terms',sum((min(8-b,c)+1)*sum(1 for v in range(225) if sz[v]<=n) for (n,a,b,c) in tu),'rows',sum(sum(1 for v in range(225) if sz[v]<=n) for (n,a,b,c) in tu))
