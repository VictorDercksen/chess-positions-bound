# referee: replay of the 1016 schedules with one home pawn, own rules. W: unknown kind (Q,R,N,B), V: unknown Q,R,N. usage: ck3.py part parts out
import pickle,sys,os
part,parts=int(sys.argv[1]),int(sys.argv[2])
S,bad=pickle.load(open('../v3/v3a/sched/sched1.pkl','rb'))
RY=[[] for _ in range(64)];NT=[[] for _ in range(64)];KT=[[] for _ in range(64)]
for s in range(64):
    x,y=s&7,s>>3
    for d in ((1,0),(-1,0),(0,1),(0,-1),(1,1),(1,-1),(-1,1),(-1,-1)):
        r=[];a,b=x+d[0],y+d[1]
        while 0<=a<8 and 0<=b<8:r.append(b*8+a);a+=d[0];b+=d[1]
        RY[s].append(r)
        if r:KT[s].append(r[0])
    for a in range(8):
        for b in range(8):
            if abs(a-x)*abs(b-y)==2:NT[s].append(b*8+a)
def att(b,c,t):# is square t attacked by colour c
    for s in NT[t]:
        m=b.get(s)
        if m and m[0]==c and m[1] in 'NWV':return True
    for d in range(8):
        for i,s in enumerate(RY[t][d]):
            m=b.get(s)
            if m:
                if m[0]==c:
                    k=m[1]
                    if k in 'QWV' or (k=='R' and d<4) or (k=='B' and d>3) or (k=='K' and i==0):return True
                    if k=='P' and i==0 and d>3 and ((s>>3)<(t>>3))==(c==0):return True
                break
    return False
def quiet(b):
    w=0
    for s,(c,k) in b.items():
        if k=='K':
            w+=1
            if att(b,1-c,s):return False
    assert w==2
    return True
def col(s):return ((s&7)+(s>>3))&1
def replay(C):
    ops,fin,tm=S[C];b={}
    for f,k in enumerate('RNBQKBNR'):b[f]=(0,k);b[56+f]=(1,k);b[8+f]=(0,'P');b[48+f]=(1,'P')
    pr=[(6,21),(62,45)];tk=['N','N'];del b[6];del b[62];cap=[0,0];prom=[];wid={};tr=0
    def st():
        o=[]
        for u in (pr[0] or (None,)):
            for v in (pr[1] or (None,)):
                e={}
                if u is not None:e[u]=(0,tk[0])
                if v is not None:e[v]=(1,tk[1])
                o.append(e)
        return o
    def ok():
        for e in st():
            assert not any(k in b for k in e)
            bb=dict(b);bb.update(e);assert quiet(bb),'check'
    ok()
    for m in ops:
        if m[0]=='settle':
            c,u,v=m[1:];assert set(pr[c])=={u,v} and pr[1-c];b[u]=(c,tk[c]);pr[c]=None
        elif m[0]=='tempo':
            c,u,v=m[1:];assert pr[c] is None and b[u][0]==c and b[u][1] in 'QRNB';k=b.pop(u)[1]
            assert u!=v and v not in b and v not in pr[1-c] and u not in pr[1-c]
            assert (v in NT[u]) if k=='N' else (v in KT[u] and ((u^v)&7==0 or u>>3==v>>3) and k in 'QR')
            pr[c]=(u,v);tk[c]=k
        else:
            tag,c,s,t,z=m;assert pr[1-c] and b[s][0]==c;k=b.pop(s)[1];E=st();occ=set(b)
            for e in E:occ|=set(e)
            assert s!=t
            if tag=='m':
                assert k in 'PK'
                if k=='K':assert t in KT[s] and t not in occ;b[t]=(c,k)
                else:
                    f=8 if c==0 else -8
                    if (t-s)%8==0:
                        assert t not in occ
                        if t-s==2*f:assert s>>3==(1 if c==0 else 6) and s+f not in occ
                        else:assert t-s==f
                    else:assert abs((s&7)-(t&7))==1 and (t>>3)-(s>>3)==(1 if c==0 else -1) and b.get(t)==(1-c,'P');cap[c]+=1
                    last=(t>>3) in (0,7);assert last==bool(z);b[t]=(c,{0:'P',1:'W',2:'V'}[z])
                    if last:wid[t]=len(prom);prom.append((c,col(t),z))
            else:
                assert k==z and k not in 'PK' and t not in occ
                for q in {'W':'QRNB','V':'QRN'}.get(k,k):
                    if q=='B':assert col(s)==col(t)
                    tr+=1;seen={s};fr=[s];g=False
                    for u in fr:
                        if u==t:g=True;break
                        nx=[]
                        if q=='N':nx=[v for v in NT[u] if v not in occ]
                        else:
                            for d in range(8):
                                if (q=='R' and d>3) or (q=='B' and d<4):continue
                                for v in RY[u][d]:
                                    if v in occ:break
                                    nx.append(v)
                        for v in nx:
                            if v in seen:continue
                            seen.add(v);good=True
                            for e in E:
                                bb=dict(b);bb.update(e);bb[v]=(c,q)
                                if not quiet(bb):good=False;break
                            if good:fr.append(v)
                    assert g,('no path',m,q)
                b[t]=(c,k)
                if k in 'WV':wid[t]=wid.pop(s)
        ok()
    full=dict(b)
    for c in (0,1):full[pr[c][0]]=(c,tk[c])
    assert full==fin and tr
    # final set-up
    home=[(om if r=='W' else be,r) for om,be,WD,r in C if r];assert len(home)==1
    f,r=home[0];H='abcdefgh'.index(f)+(8 if r=='W' else 48);assert full[H]==(0 if r=='W' else 1,'P') and sum(v[1]=='P' for v in full.values())==1
    want={0:(0,'K'),56:(1,'K'),1:(0,'N'),8:(0,'R'),9:(0,'B'),57:(1,'N'),48:(1,'R'),49:(1,'B'),7:(0,'R'),63:(1,'R')};want[H]=full[H]
    for s,m in want.items():assert full[s]==m,(s,full.get(s))
    assert 6 not in full and 62 not in full and len(full)==28 and sum(pr[0])==13 and sum(pr[1])==125
    x=sum(p[2] for p in C);assert cap==[x,4-x] and sum(v[0]==0 for v in full.values())==12+x
    for s,i in wid.items():assert prom[i][1]==col(s)
    # orig men: per side Q,2R,2N,B dark,B light
    for c in (0,1):
        l=sorted(v[1] for v in full.values() if v[0]==c and v[1] in 'QRBN');assert l==['B','B','N','N','Q','R','R'],l
        assert {col(s) for s,v in full.items() if v==(c,'B')}=={0,1}
    P=[0]*4
    for c,l,z in prom:
        if z==1:P[2*c+l]+=1
    # windows: free 3x4 / 4x3 with at most 5 men and at most 3 possible bishops of each square colour
    ww=[]
    for w,h in ((3,4),(4,3)):
        for y in range(9-h):
            for a in range(9-w):
                q=[(y+j)*8+a+i for i in range(w) for j in range(h)]
                m=[full[s] for s in q if s in full];
                if any(full[s][1] in 'KP' for s in q if s in full) or any(s in (1,8,9,57,48,49,7,6,63,62,17,10,41,50) for s in q):continue
                nb=[sum(1 for s in q if s in full and full[s][1] in 'BW' and col(s)==e) for e in (0,1)]
                if len(m)<=5 and max(nb)<=3:ww.append(sum(1<<s for s in q))
    return (r,H&7),x,tuple(P),len(ops),tr,ww
fn=sys.argv[3];done=set()
if os.path.exists(fn):
    for l in open(fn):done.add(int(l.split()[0]))
f=open(fn,'a')
for i,C in enumerate(sorted(S)):
    if i%parts!=part or i in done:continue
    try:R=replay(C);f.write('%d OK %s %d %d %d %d %d %d %d | %s\n'%(i,R[0][0],R[0][1],R[1],*R[2],R[4],' '.join(map(str,R[5]))))
    except AssertionError as e:f.write('%d FAIL %s %s\n'%(i,C,e))
    f.flush()
f.write('99999 END\n')
