import sys,traceback,random
from game import *
def note(H):
    K=[]
    for f,l in traceback.walk_tb(sys.exc_info()[2]):
        K.append((f.f_code.co_name,l,{k:v for k,v in f.f_locals.items() if k in ('o','t','depth')}))
    k=str(K);H[k]=H.get(k,0)+1
src=open('v0test.py').read().replace("as e: last=e;continue","as e: last=e;note(H);S[0]=g;continue").split("if __name__")[0]
ns={'H':{},'S':[None],'note':note};exec(src,ns);tb=R.from_fen(sys.argv[1])[0]
try: ns['solve'](tb,0,random.Random(3));print('ok')
except Stuck: pass
for k,v in sorted(ns['H'].items(),key=lambda z:-z[1])[:3]: print(v,k[-700:])
if ns['S'][0]:
    b=ns['S'][0].b
    for y in range(7,-1,-1): print(''.join((b[8*y+x][1] if b[8*y+x][0]==0 else b[8*y+x][1].lower()) if b[8*y+x] else '.' for x in range(8)))
