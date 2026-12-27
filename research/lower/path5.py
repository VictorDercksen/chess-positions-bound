"""Walk plan for every start class.  State: (a, b, ga, gb); g = the closed corner next to a king on a b1-type square may hold an unknown man ("guest"), so the king may not enter it before it has left.
At normal nodes (all neighbours exchangeable) both kings may choose new directions.  Output walkplan.txt (steps) and nodeset.txt (canonical nodes with all tempo dominoes that must be linked)."""
from path4 import *
btype=lambda s: s not in C and any(ch(s,c)==1 for c in C)
def corner(s): return next(c for c in C if ch(s,c)==1)
def phase(st):
    """all monotone walks from a normal state; returns {normal state or goal: steps}"""
    a,b,ga,gb=st;out={}
    for da in dirs(a):
        for db in dirs(b):
            if ga and a+da==corner(a): fa=False
            else: fa=True
            fb=not(gb and b+db==corner(b))
            q=[(a,b)];pre={(a,b):None}
            for u in q:
                x,y=u
                if u!=(a,b) and u in norm:
                    s=(x,y,ga and x==a,gb and y==b)
                    if s not in out:
                        p=[];w=u
                        while pre[w]:p.append((pre[w],w));w=pre[w]
                        out[s]=p[::-1]
                n=[]
                if fa and not(x in C and x!=a) and (x+da) in E and ch(x,x+da)==1 and (x,x+da,y) in ST:n.append((x+da,y))
                if fb and not(y in C and y!=b) and (y+db) in E and ch(y,y+db)==1 and (y,y+db,x) in ST:n.append((x,y+db))
                for v in n:
                    if v not in pre:pre[v]=u;q.append(v)
    return out
goal=lambda s: s[0] in C and s[1] in C and (s[0]%8==s[1]%8 or s[0]//8==s[1]//8)
def plan(a,b):
    s=(a,b,btype(a),btype(b));q=[s];pre={s:None}
    for u in q:
        if goal(u):
            p=[]
            while pre[u]:
                v,w=pre[u];p=w+[('N',u)]+p;u=v
            return p
        for v,w in phase(u).items():
            if v not in pre:pre[v]=(u,w);q.append(v)
    return None
if __name__=='__main__':
    need=collections.defaultdict(set)
    def add(a,b,t):
        best=min(((sy(a,g),sy(b,g)),g,0) if (sy(a,g),sy(b,g))<=(sy(b,g),sy(a,g)) else ((sy(b,g),sy(a,g)),g,1) for g in range(8))
        k,g,s=best;m=[sy(x,g) for x in t]
        if s:m=m[2:]+m[:2]
        need[k].add(tuple(m))
    sw=lambda t:t[2:]+t[:2]
    f=open('walkplan.txt','w');starts=[]
    for a,b in sorted(norm):
        if can((a,b))!=(a,b): continue
        p=plan(a,b)
        print(nm(a)+nm(b), 'NO PLAN' if p is None else ' '.join(nm(x[1][0])+nm(x[1][1]) if x[0]!='N' else '*' for x in p))
        if p is None: continue
        starts.append((a,b))
        def nrm(a,b): add(a,b,A[(a,b)]);add(a,b,sw(A[(b,a)]))
        nrm(a,b);f.write('START %d %d\n'%(a,b))
        for x in p:
            if x[0]=='N': nrm(*x[1][:2]);f.write('NORMAL %d %d\n'%x[1][:2]);continue
            (u,v),(u2,v2)=x
            if v==v2: t=ST[(u,u2,v)]
            else: t=sw(ST[(v,v2,u)])
            add(u,v,t);add(u2,v2,t);f.write('STEP %d %d %d %d  %d %d %d %d\n'%(u,v,u2,v2,*t))
    add(0,56,[7,6,63,62])
    with open('nodeset.txt','w') as g:
        for k,v in sorted(need.items()):
            g.write('%d %d %d %d'%(*k,int(k in starts),len(v)));[g.write('  %d %d %d %d'%t) for t in sorted(v)];g.write('\n')
    print(len(need),'canonical nodes; starts',[nm(a)+nm(b) for a,b in starts])
