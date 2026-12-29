# Boxes for the counted set: White to move, mate by a knight on c7 (A) or b6 (B). Disjoint by construction.
import itertools
sq=lambda n:(ord(n[0])-97)+8*(int(n[1])-1)
bit={'.':1,'N':4,'B':8,'R':16,'Q':32,'n':256,'b':512,'r':1024,'q':2048,'K':64,'k':4096}
ALL=sum(bit[c] for c in '.NBRQnbrq'); m=lambda s:sum(bit[c] for c in s); no=lambda s:ALL&~m(s)
def rays(sqs,bad,closed,extra={}):
    # first man on the ray must not be in bad: one option for every place of the first man, and "all empty" if allowed
    out=[]
    for k,s in enumerate(sqs):
        d={t:1 for t in sqs[:k]}; d[s]=no('.'+bad); out.append(d)
    if not closed: out.append({t:1 for t in sqs})
    return out
def merge(*ds):
    r={}
    for d in ds:
        for k,v in d.items(): r[k]=r.get(k,ALL)&v
    return r
V0={'b1':m('NBRQnb'),'a2':m('NBRQnb'),'b2':m('NBRQnr'),'b3':no('n'),'c2':no('n')}
def gen():
    B=[]
    SA=['a6','e8','e6','d5','b5']; SB=['a4','c4','d5','d7','c8']
    base=merge(V0,{'b8':m('rn'),'a7':m('qrbn'),'b7':m('bn'),'c7':m('.qrbn'),'c8':no('qr'),'d8':no('qb'),'b6':no('N')},{s:no('n') for s in SA})
    for src in range(5):
        S={SA[j]:no('Nn') for j in range(src)}; S[SA[src]]=m('N')
        for c in rays(['c6','c5','c4','c3','c2','c1'],'qr',False):
            for r in rays(['d7','e7'],'qr',True):
                for d in rays(['d6','e5'],'qb',True):
                    for e in rays(['b6'],'qb',True)+[{'b6':1,'a5':no('qb')}]:
                        x=merge(base,S,c,r,d,e)
                        if all(x.values()): B.append(('A',SA[src],'c7',x))
    base=merge(V0,{'a7':m('rn'),'b7':m('bn'),'b6':m('.qrbn'),'c7':no('N'),'a5':no('qb'),'a6':no('qr')},{s:no('n') for s in SB})
    for case in (0,1):
        K={'b8':m('qb')} if case==0 else merge({'b8':m('rn')},{s:no('N') for s in SA})
        for src in range(5):
            S={SB[j]:no('Nn') for j in range(src)}; S[SB[src]]=m('N')
            fr=[merge(o,{} ) for o in rays(['b5','b4','b3'],'qr',True)]+[{'b5':1,'b4':1,'b3':1,'b2':m('NBRQn')}]
            for f in fr:
                for r in rays(['c6','d6','e6'],'qr',True):
                    for d in rays(['c5','d4','e3'],'qb',True):
                        for e in rays(['c7'],'qb',True)+[{'c7':1,'d8':no('qb')}]:
                            x=merge(base,K,S,f,r,d,e)
                            if all(x.values()): B.append(('B',SB[src],'b6',x))
    return B
if __name__=='__main__':
    import sys
    B=gen(); print(len(B),file=sys.stderr)
    for k,s,t,x in B:
        M=[ALL]*64; M[0]=64; M[56]=4096
        for q,v in x.items(): M[sq(q)]=v
        print(k,sq(s),sq(t),*('%x'%v for v in M))
