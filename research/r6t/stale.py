# stale.py : for the modules below R6TabE and R6CrTab: olean older than source or than the olean of an import
import os,re
W='/home/claude/wt-r6t/';O=W+'.lake/build/lib/lean/'
seen={};bad=[]
def mt(p): return os.path.getmtime(p) if os.path.exists(p) else None
def go(m):
    if m in seen: return
    seen[m]=1; s=W+m.replace('.','/')+'.lean'; o=O+m.replace('.','/')+'.olean'
    if not os.path.exists(s): bad.append((m,'no source')); return
    im=[x for x in re.findall(r'^import (\S+)',open(s).read(),re.M) if x.startswith('ChessBound')]
    for i in im: go(i)
    t=mt(o)
    if t is None: bad.append((m,'no olean')); return
    if t<mt(s): bad.append((m,'source newer'))
    for i in im:
        u=mt(O+i.replace('.','/')+'.olean')
        if u and u>t: bad.append((m,'import newer '+i))
import sys
sys.setrecursionlimit(10000)
for r in sys.argv[1:]: go('ChessBound.'+r)
print(len(seen),'modules'); [print(*b) for b in bad]; print(len(bad),'bad')
