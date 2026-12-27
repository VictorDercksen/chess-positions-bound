import sys;sys.path.insert(0,'/home/claude/r3/tracks/check_lower');sys.dont_write_bytecode=True
import rules_own as RU
sq=lambda x:'abcdefgh'.index(x[0])+8*(int(x[1])-1)
def bd(f):
    o=['.']*64
    for i,r in enumerate(f.split('/')):
        x=0
        for ch in r:
            if ch.isdigit():x+=int(ch)
            else:o[(7-i)*8+x]=ch;x+=1
    return ''.join(o)
out=open('finals.txt','w');n=bad=0;seen=set();L=[]
for fn in sys.argv[1:]:
    for l in open(fn):
        if ';' not in l:continue
        f,m=l.split(';',1);f=f.split();m=m.split()
        if not m or m[0].startswith('config'):continue
        p=RU.initial();ok=True
        for u in m:
            q=RU.legal(p,sq(u[:2]),sq(u[2:4]),u[4].upper() if len(u)>4 else None)
            if q is None:ok=False;break
            p=q
        e=''.join('.' if x is None else (x[1] if x[0]==0 else x[1].lower()) for x in p.b)
        if not(ok and e==bd(f[0]) and 'wb'[p.t]==f[1] and not any(p.cr) and p.ep is None and RU.kingsafe(p.b,0) and RU.kingsafe(p.b,1)):bad+=1;print('BAD',fn,f[0],ok);continue
        n+=1;L.append(len(m))
        if (e,f[1]) not in seen:seen.add((e,f[1]));out.write(e+' '+fn.split('_')[-1]+' '+f[1]+'\n')
print('legal games ending in the stated position',n,'bad',bad,'distinct',len(seen),'plies',min(L),max(L))
