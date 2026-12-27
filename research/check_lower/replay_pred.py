import sys,rules_own as RU
sq=lambda x:'abcdefgh'.index(x[0])+8*(int(x[1])-1)
def inV0(b):
    import collections
    c=collections.Counter(b);w=sum(v for k,v in c.items() if k.isupper());n=64-c['.']
    if n!=28 or not 12<=w<=16 or c['P']+c['p'] or b[0]!='K' or b[56]!='k' or c['K']!=1 or c['k']!=1:return False
    D={1:0,0:0}
    for col in(0,1):
        f=str.upper if col==0 else str.lower
        if c[f('q')]<1 or c[f('r')]<2 or c[f('n')]<2:return False
        for p in(0,1):
            m=sum(b[s]==f('b') and (s%8+s//8)%2==p for s in range(64));D[p]+=m
            if m<1:return False
    if max(D.values())>4:return False
    G=lambda x:b[sq(x)]
    if G('b3')=='n' or G('c2')=='n' or G('b6')=='N' or G('c7')=='N':return False
    if not(G('b1') in'QRNBnb' and G('a2') in'QRNBnb' and G('b2') in'QRNBnr' and G('b8') in'qrnbNB' and G('a7') in'qrnbNB' and G('b7') in'qrnbNR'):return False
    if not((G('b1') in'QR' and G('c1')=='.') or (G('a2') in'QR' and G('a3')=='.') or (G('b2') in'QB' and G('c3')=='.')):return False
    if not((G('b8') in'qr' and G('c8')=='.') or (G('a7') in'qr' and G('a6')=='.') or (G('b7') in'qb' and G('c6')=='.')):return False
    for r0 in(0,4):
        S=[8*r+f for r in range(r0,r0+4) for f in(5,6,7)]
        if sum(b[s]!='.' for s in S)<=5 and all(sum(b[s] in'Bb' and (s%8+s//8)%2==p for s in S)<=3 for p in(0,1)):return True
    return False
