"""Path search in normal form.  Every king walks along its own side (one direction) to a corner, in turns; distance >= 4 always (steps checked by walk4).  Corner pairs on a common side = node of V0; opposite corners = start node a1h8 again."""
import collections
def sy(s,g):
    x,y=s%8,s//8
    if g&1:x=7-x
    if g&2:y=7-y
    if g&4:x,y=y,x
    return y*8+x
nm=lambda s:'abcdefgh'[s%8]+str(s//8+1)
E=[s for s in range(64) if s%8 in(0,7) or s//8 in(0,7)]
ch=lambda a,b:max(abs(a%8-b%8),abs(a//8-b//8))
ST={};A={}
for fn in('steps4.txt','steps4b.txt','steps4c.txt'):
    for l in open(fn):
        k,*v=l.split();v=list(map(int,v))
        if k=='E':
            a,a2,b,*t=v
            for g in range(8): ST.setdefault((sy(a,g),sy(a2,g),sy(b,g)),[sy(x,g) for x in t])
        else:
            a,b,*t=v
            for g in range(8):
                if k=='A':A.setdefault((sy(a,g),sy(b,g)),[sy(x,g) for x in t])
                else:A.setdefault((sy(b,g),sy(a,g)),[sy(x,g) for x in (t[2],t[3],t[0],t[1])])
C=(0,7,56,63)
norm={(a,b) for a in E for b in E if ch(a,b)>=4 and (a,b) in A and (b,a) in A}
def dirs(a): return [d for d in(1,-1,8,-8) if 0<=a+d<64 and ch(a,a+d)==1 and a+d in E]
def paths(a,b):
    """BFS over (a,b,da,db); a king in a corner after its walk is finished; returns path to corners"""
    for da in dirs(a):
        for db in dirs(b):
            q=[(a,b)];pre={(a,b):None}
            for u in q:
                x,y=u
                if x in C and y in C and (x!=a or y!=b or True) :
                    if (x==y) : continue
                    p=[u]
                    while pre[p[-1]]:p.append(pre[p[-1]])
                    if x%8==y%8 or x//8==y//8 or (a,b) not in((0,63),(63,0),(7,56),(56,7)):
                        if len(p)>1 or x%8==y%8 or x//8==y//8: return p[::-1],(da,db)
                n=[]
                if not(x in C and x!=a) and (x+da) in E and ch(x,x+da)==1 and (x,x+da,y) in ST:n.append((x+da,y))
                if not(y in C and y!=b) and (y+db) in E and ch(y,y+db)==1 and (y,y+db,x) in ST:n.append((x,y+db))
                for v in n:
                    if v not in pre:pre[v]=u;q.append(v)
    return None
can=lambda n: min(min((sy(n[0],g),sy(n[1],g)),(sy(n[1],g),sy(n[0],g))) for g in range(8))
if __name__=='__main__':
    print(len(ST),'directed steps',len(norm),'normal nodes')
    seen=set()
    for a in E:
        for b in E:
            if ch(a,b)<3: continue
            c=can((a,b))
            if c in seen: continue
            seen.add(c);a_,b_=c
            r=paths(a_,b_) if c in norm else None
            print(nm(a_)+nm(b_),'normal' if c in norm else 'not normal', ' '.join(nm(x)+nm(y) for x,y in r[0]) if r else '-')
