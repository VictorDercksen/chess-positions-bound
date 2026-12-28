"""Schedules with pawns that stay at home.  Built on St of tracks/lower/sched.py (every transfer of a promoted man is checked for all four kinds, other promoted men count as queen + knight).
Case = list of four pairs (ab, cd, ef, gh); each pair = (om, be, WD, r): white pawns go up file om, black ones down file be; WD: white makes the capture; r in '', 'W' (white pawn stays on om2), 'B' (black pawn stays on be7).
Final position: kings a1, a8; b1 N, a2 R, b2 B (or the pawn that stays there), same for Black; tempo rooks h1/g1, h8/g8."""
import random,sys,pickle,copy
from sched5 import *
def kd(pk,c): return pk[c] if isinstance(pk,tuple) else pk
def adv(S,f,c,to,pk=1):
    """pawn of colour c, the most advanced one below `to` on file f, goes to rank `to`"""
    rk=[r for r in range(1,9) if S.b.get(sq(f+str(r)))==(c,'P')]
    rk=[r for r in rk if (r<to if c==0 else r>to)]
    if not rk: raise Fail('no pawn')
    r=max(rk) if c==0 else min(rk)
    d=1 if c==0 else -1
    if r==to: return
    if r==(2 if c==0 else 7) and abs(to-r)>=2 and not S.blocked(sq(f+str(r+2*d))): S.m(f+str(r),f+str(r+2*d));r+=2*d
    while r!=to: S.m(f+str(r),f+str(r+d),kd(pk,c) if r+d in(1,8) else None);r+=d
def promote(S,f,c,store,pk=1):
    adv(S,f,c,8 if c==0 else 1,pk);S.go(f+('8' if c==0 else '1'),store())
def pre(S,f,p):
    """the pawns of file f make room for bishops on the neighbouring file, unless one of them stays at home"""
    if not(p[3]=='W' and p[0]==f) and S.b.get(sq(f+'2'))==(0,'P') and not S.blocked(sq(f+'3')): S.m(f+'2',f+'3')
    if not(p[3]=='B' and p[1]==f) and S.b.get(sq(f+'7'))==(1,'P') and not S.blocked(sq(f+'6')): S.m(f+'7',f+'6')
def pairp(S,p,store,hook=None):
    om,be,WD,r=p[:4];o,b=om,be;pk=p[4]
    adv(S,b,0,4);adv(S,o,1,5)
    if WD:
        S.m(b+'4',o+'5')
        if r!='W': adv(S,o,0,4) if S.b.get(sq(o+'2'))==(0,'P') else None
        if r!='B': adv(S,b,1,5)
        hook and hook()
        if r!='B': promote(S,b,1,store,pk)
        promote(S,o,0,store,pk)
        if r!='W': promote(S,o,0,store,pk)
    else:
        S.m(o+'5',b+'4')
        if r!='B': adv(S,b,1,5)
        if r!='W': adv(S,o,0,4)
        hook and hook()
        if r!='W': promote(S,o,0,store,pk)
        promote(S,b,1,store,pk)
        if r!='B': promote(S,b,1,store,pk)
def ph1(S,C):
    om,be,WD,r=C[0][:4]; assert om=='b' and be=='a'
    pk=C[0][4]
    S.go('b8',st1());S.m('a2','a4');S.go('a1',[sq('a3')]);S.go('a3',st1());S.m('b7','b5')
    if WD:
        S.m('a4','b5')
        if r!='W': S.m('b2','b4')
        if r!='B': S.m('a7','a5');promote(S,'a',1,st1,pk)
        promote(S,'b',0,st1,pk)
        if r!='W': promote(S,'b',0,st1,pk)
    else:
        S.m('b5','a4')
        if r!='B': S.m('a7','a5')
        if r!='W': S.m('b2','b4');promote(S,'b',0,st1,pk)
        promote(S,'a',1,st1,pk)
        if r!='B': promote(S,'a',1,st1,pk)
def ph2(S,C):
    ab=allst('ab');r0=C[0][3]
    if r0=='W':# b2 stays: the bishop c1 leaves over d2
        if C[1][1]=='d' or (C[1][0]=='d' and C[1][3]!='W'): S.m('d2','d3')
        else: raise Fail('cage c1')
        S.go('c1',st1()+ab);S.go('d1',st1()+F('ab',(3,4,5)))
    else:
        S.go('c1',[sq('a3')]);S.go('d1',st1()+F('ab',(4,5)));S.go('a3',[sq('b2')])
    rr=[s for s in find(S,0,'R') if s!=sq('h1')][0];S.go(rr,[sq('a2')]);S.go('b1',st1()+ab)
    if r0=='B':
        S.go('c8',[sq('a6'),sq('b7')]+ab);S.go('d8',st1()+F('ab',(4,5)));S.go('a8',st1()+ab)
        x=[s for s in find(S,1,'B') if (s%8+s//8)%2==1][0];S.go(x,[sq('b7')])
    else:
        S.go('c8',[sq('a6')]);S.go('d8',st1()+F('ab',(4,5)));S.go('a6',[sq('b7')]);S.go('a8',[sq('a7')])
    for p in ('e1','d1'),('d1','c1'),('c1','b1'),('b1','a1'): S.m(*p)
    for p in ('e8','d8'),('d8','c8'),('c8','b8'),('b8','a8'): S.m(*p)
    n=find(S,0,'N')[0];S.go(n,[sq('b1')]);n=find(S,1,'N')[0];S.go(n,[sq('b8')])
def ph3(S,C):
    for c,o,u,v in ((0,'g1','h1','g1'),(1,'g8','h8','g8')): S.change(c,sq(o),sq(u),sq(v),allst('ab')+allst('efgh'))
    keep=lambda: allst('ab')+allst('efgh')
    clear(S,'cd',(1,3,4,5,6,8),keep);pre(S,'e',C[2]);pairp(S,C[1],keep)
def ph4(S,C):
    keep3=lambda: allst('abcd')+F('cd',(1,2,7,8))+allst('gh')
    clear(S,'ef',(3,4,5,6),keep3);pre(S,'g',C[3])
    pairp(S,C[2],keep3,hook=lambda: (S.b.get(sq('f8'))==(1,'B') and S.go('f8',keep3()),S.b.get(sq('f1'))==(0,'B') and S.go('f1',keep3())))
def ph5(S,C):
    keep4=lambda: allst('abcdef')+F('cdef',(2,7))+F('ef',(1,8))
    clear(S,'cd',(1,8),keep4);clear(S,'gh',(3,4,5,6),keep4)
    for c,u,v in ((0,'d1','c1'),(1,'d8','c8')): S.change(c,None,sq(u),sq(v),None)
    pairp(S,C[3],keep4)
    fin=lambda: allst('cdef')+F('cdef',(2,7))
    clear(S,'gh',(1,8),fin)
    for c,u,v in ((0,'h1','g1'),(1,'h8','g8')): S.change(c,None,sq(u),sq(v),None)
def schedule(C,rng,tries=150,total=6000):
    S=St(rng);ph=[ph1,ph2,ph3,ph4,ph5];saved=[S.copy()];cnt=[0]*5;i=0;H={}
    while i<5:
        S=saved[i].copy();S.rng=rng
        try: ph[i](S,C);saved=saved[:i+1]+[S];cnt[i]=0;i+=1
        except Fail as e:
            H[(i,str(e))]=H.get((i,str(e)),0)+1;cnt[i]+=1
            if cnt[i]>=tries:
                cnt[i]=0;i=max(0,i-1)
            if sum(H.values())>total: raise Fail(str(sorted(H.items(),key=lambda z:-z[1])[:5]))
    return saved[-1]
if __name__=='__main__':
    OR=[('b','a'),('c','d'),('f','e'),('g','h')]
    import time
    for (i,r,rev) in [(0,'',0),(0,'W',0),(0,'B',0),(1,'W',0),(1,'B',0),(1,'W',1),(1,'B',1),(2,'W',0),(2,'B',0),(2,'W',1),(2,'B',1),(3,'W',0),(3,'B',0),(3,'W',1),(3,'B',1)]:
        C=[]
        for j in range(4):
            o,b=OR[j]
            if j==i and rev:o,b=b,o
            C.append((o,b,True,r if j==i else ''))
        t=time.time()
        try: S=schedule(C,random.Random(1));print(C[i],'OK',len(S.ops),show(S) if i==0 else '',round(time.time()-t,1),flush=True)
        except Fail as e: print(C[i],'FAIL',str(e)[:300],round(time.time()-t,1),flush=True)
