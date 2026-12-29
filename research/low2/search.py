# Search for the opening game of a family: search.py name frame "caps" [early kinds] ; writes research/low2/open/<name>.json
import sys,json,time,ast
sys.path.insert(0,'/home/claude/wt-low2/research/low2')
from design import design,show
import opengame as og
name,fr,caps=sys.argv[1],sys.argv[2],ast.literal_eval(sys.argv[3]); ek=ast.literal_eval(sys.argv[4]) if len(sys.argv)>4 else None
t0=time.time(); limit=float(sys.argv[5]) if len(sys.argv)>5 else 3000
s=0
while time.time()-t0<limit:
    c=design(fr,caps,s//4,ek)
    if c is None: s+=4; continue
    g=og.attempt(c,s); s+=1
    if g is None: continue
    b=dict(g.b); wt=[x for x in c['tw'] if b.get(x)==(0,og.R)]; tb=[x for x in c['tb'] if b.get(x)==(1,og.R)]
    if len(wt)!=1 or len(tb)!=1: continue
    del b[wt[0]]; del b[tb[0]]
    if b!=og.target(c): continue
    c['near']=sorted(c['near']); c['game']=[g.ms,wt[0],tb[0],g.turn]
    json.dump(c,open(f'/home/claude/wt-low2/research/low2/open/{name}.json','w'))
    print(name,'found',s,len(g.ms),'%.0f s'%(time.time()-t0),flush=True); break
else: print(name,'not found',s,flush=True)
