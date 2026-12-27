"""remove from classD_final.txt the ray tables that use a tempo pair which failed in links.log; write classV1.txt (same numbering)"""
import re
nm=lambda s:'abcdefgh'[s%8]+str(s//8+1)
F={}
for l in open('links.log'):
    m=re.match(r'config (\d+) \((\S+) (\S+)\) tempo lines (\d) (\d)',l)
    if m: F.setdefault(int(m[1]),[]).append((int(m[4]),int(m[5])))
nl=set(tuple(l.split()[1:3]) for l in open('links.log') if 'not all linked' in l);nl={a+b.rstrip(':') for a,b in nl}
out=[];keep=[];rm=0
for i,c in enumerate(open('classD_final.txt').read().split('CLASS ')[1:]):
    L=c.rstrip('\n').split('\n');a,b=map(int,L[0].split()[:2]);head=[];T=[[],[]];side=-1
    for l in L:
        if l.startswith('T '): side+=1
        elif side<0: head.append(l)
        else: T[side].append(l)
    fail=set(F.get(i,[]))
    if nm(a)+nm(b) in nl or len(fail)>4: T=[[],[]];rm+=1;fail=set()
    while fail: # remove the tempo line that kills most failing pairs, prefer the one with fewer rows
        best=min(((-sum(1 for f in fail if f[s]==g),sum(1 for r in T[s] if int(r.split()[1])==g),s,g) for s in(0,1) for g in {f[s] for f in fail}))
        _,_,s,g=best;T[s]=[r for r in T[s] if int(r.split()[1])!=g];fail={f for f in fail if f[s]!=g}
    if T[0] and T[1]: keep.append(i)
    out.append('CLASS '+'\n'.join(head)+'\n'+'\n'.join('T %d\n'%len(t)+''.join(r+'\n' for r in t) for t in T).replace('\n\n','\n'))
open('classV1.txt','w').write(''.join(o if o.endswith('\n') else o+'\n' for o in out))
order=[int(x) for x in open('order.txt').read().split() if int(x) in keep];open('orderV1.txt','w').write(' '.join(map(str,order)))
print('configurations with nonempty tables',len(keep),'emptied',rm,'pruned',len(F)-0)
