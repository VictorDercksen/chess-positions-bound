import sys,traceback
src=open('v1test.py').read().replace("as e: H[str(e)[:40]]+=1;continue","as e:\n            K=[]\n            for f,l in traceback.walk_tb(sys.exc_info()[2]): K.append((f.f_code.co_name,l,{k:v for k,v in f.f_locals.items() if k in ('o','t','n','depth','a','a2','c')}))\n            LOG.append((str(K),(g if 'g' in dir() else pre).b if 1 else None));H[str(e)[:40]]+=1;continue").split("if __name__")[0]
ns={'LOG':[],'traceback':traceback};exec("import sys,traceback\n"+src,ns);R=ns['R'];tb=R.from_fen(sys.argv[1])[0]
try: g=ns['solve1'](tb,0,ns['random'].Random(3),int(sys.argv[2]));print('ok',len(g.mv))
except ns['Stuck'] as e: print(e)
from collections import Counter
for k,v in Counter(k[-600:] for k,_ in ns['LOG']).most_common(4): print(v,k)
if ns['LOG']:
    b=ns['LOG'][-1][1]
    for y in range(7,-1,-1): print(''.join((b[8*y+x][1] if b[8*y+x][0]==0 else b[8*y+x][1].lower()) if b[8*y+x] else '.' for x in range(8)))
