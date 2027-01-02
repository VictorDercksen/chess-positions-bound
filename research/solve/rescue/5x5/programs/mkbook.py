# opening book for side S: python3 mkbook.py w|b out.txt ms minmen "start fen"
import sys,pyffish as f,os,collections
from ffe import E
S,out,ms,mm=sys.argv[1],sys.argv[2],int(sys.argv[3]),int(sys.argv[4])
roots=sys.argv[5:] or ['rnbqk/ppppp/5/PPPPP/RNBQK w']
C=dict(p=.3,n=.69,b=.68,r=.8,q=1.0,k=0)
def cost(b):return sum(C[c.lower()] for c in b if c.isalpha() and c.isupper()!=(S=='w'))
def mir(b):return '/'.join(r[::-1] for r in b.split('/'))
men=lambda b:sum(c.isalpha() for c in b)
def key(F):
    b,t=F.split()[:2];return min(b,mir(b))+' '+t
full=lambda k:k+' - - 0 1'
have={}
if os.path.exists(out):
    for l in open(out):
        p=l.split()
        if len(p)>=3:have[p[0]+' '+p[1]]=p[2]
e=E(1,256,5);q=collections.deque();seen=set()
def push(F):
    k=key(F)
    if k not in seen and men(k.split()[0])>=mm:seen.add(k);q.append(k)
for r in roots:
    if r.split()[1]==S:push(r)
    else:
        for m in f.legal_moves('gardner',full(r),[]):push(f.get_fen('gardner',full(r),[m]))
o=open(out,'a');n=0;bad=0
while q:
    k=q.popleft();F=full(k)
    if not f.legal_moves('gardner',F,[]):continue
    if k in have:m=have[k]
    else:
        d=e.go(k,ms);v=[]
        for t,s,dep,pv in d.values():
            c=s if t=='cp' else (30000-abs(s))*(1 if s>0 else -1)
            v.append((c,pv))
        b=max(c for c,_ in v)
        if b<-150:bad+=1;print('bad',k,b,flush=True)
        w=[]
        for c,pv in v:
            if c<min(b-40,300) and c<b-250*(b>300) :continue
            if b<=300 and c<b-40:continue
            G=f.get_fen('gardner',F,pv);w.append((cost(G.split()[0])*100-min(c,1500)*.3,pv[0],c))
        m=min(w)[1];o.write(f'{k} {m}\n');o.flush()
    n+=1
    if n%100==0:print(n,'done',len(q),'queued',men(k.split()[0]),'men',flush=True)
    G=f.get_fen('gardner',F,[m])
    for r in f.legal_moves('gardner',G,[]):push(f.get_fen('gardner',G,[r]))
print('finished',n,'positions, bad',bad)
