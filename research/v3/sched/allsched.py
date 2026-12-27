"""all cases with exactly one home pawn (white b..h or black a, c..h; white a2 and black b7 by exchange of colours).  output sched1.pkl: dict case -> ops, final board, tempo"""
import random,pickle,itertools,sys,time
from sched3 import *
OR=[('b','a'),('c','d'),('f','e'),('g','h')]
out={};bad=[]
try: out,bad=pickle.load(open('sched1.pkl','rb'))
except Exception: pass
t0=time.time()
for i in range(4):
  for r in 'WB':
    for rev in itertools.product((0,),(0,1),(0,1),(0,1)):
      for WD in itertools.product((False,True),repeat=4):
        C=tuple((OR[j][::-1] if rev[j] else OR[j])+(WD[j],r if i==j else '') for j in range(4))
        if C in out or C in bad: continue
        ok=False
        for seed in range(3):
            try: S=schedule(C,random.Random(seed),tries=60,total=1500);out[C]=(S.ops,S.b,S.T);ok=True;break
            except Fail as e: msg=str(e)
        if not ok: bad.append(C);print('FAIL',C,msg[:200],flush=True)
    print(i,r,len(out),len(bad),round(time.time()-t0),flush=True);pickle.dump((out,bad),open('sched1.pkl','wb'))
