# hardest looking members of mem.txt
import random
random.seed(4);L=[]
nb=lambda s:[(y*8+x) for x in range(8) for y in range(8) if max(abs(x-s%8),abs(y-s//8))==1]
for l in open('mem.txt'):
    b=l[:64];cf=int(l[64:]);q=sum(c in 'QRqr' for c in b);k,K=b.index('k'),b.index('K')
    hw=sum(b[s].islower() for s in nb(K) if b[s]!='.');hb=sum(b[s].isupper() for s in nb(k) if b[s]!='.')
    bi=sum(c in 'Bb' for c in b);kn=sum(c in 'Nn' for c in b);co=sum(b[c]!='.' for c in(0,7,56,63))
    w=sum(c.isupper() for c in b)
    L.append((b,cf,q,hw+hb,bi,kn,co,min(w,28-w)))
out=[];seen=set()
def take(key,n,name):
    c=0
    for x in sorted(L,key=key):
        if x[0] in seen:continue
        seen.add(x[0]);out.append((x,name));c+=1
        if c==n:break
take(lambda x:x[2],8,'fewQR');take(lambda x:-x[3],8,'hostile neighbours');take(lambda x:(-x[4],x[2]),6,'8 bishops');take(lambda x:(-x[5]),6,'knights');take(lambda x:(-x[6],-x[3]),6,'corners');take(lambda x:(x[7],-x[3]),6,'extreme material')
def fen(b):
    r=[]
    for y in range(7,-1,-1):
        s='';e=0
        for x in range(8):
            c=b[y*8+x]
            if c=='.':e+=1
            else:
                if e:s+=str(e)
                e=0;s+=c
        if e:s+=str(e)
        r.append(s)
    return '/'.join(r)
f=open('hard.txt','w')
for x,n in out:f.write('%s w - - ; config %d\n'%(fen(x[0]),x[1]));print(fen(x[0]),x[1:],n)
