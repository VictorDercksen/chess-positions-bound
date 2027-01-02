"""which finished runs close already; then ledger.close for a theorem of the last one"""
import json,glob,subprocess
STD={'propext','Classical.choice','Quot.sound'}
f=sorted(glob.glob('/home/claude/r3/tracks/nanoda/runs/lib*.json')+glob.glob('runs/*.json'))
D={x:json.load(open(x))['decls'] for x in f}; P=set(); ok=[]
while True:
    n=[x for x in f if x not in ok and all(s in P or s in STD for s,(k,h) in D[x].items() if k=='axiom')]
    if not n: break
    for x in n: ok.append(x); P|={s for s,(k,h) in D[x].items() if k=='thm'}
t=[s for s,(k,h) in D[ok[-1]].items() if k=='thm'][-1]
print(len(f),'runs',len(ok),'close; test target',t)
print(subprocess.run(['python3','-I','ledger.py','close',t]+ok,capture_output=True,text=True).stdout[:600])
