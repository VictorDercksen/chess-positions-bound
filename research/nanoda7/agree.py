#!/usr/bin/env python3
"""agree.py : definitions and statements that differ between the finished runs (condition 2 and 3 of ledger.close), open assumptions"""
import json,glob
g={}; bad={}; th=set(); ax={}
for f in sorted(glob.glob('/home/claude/r3/tracks/nanoda/runs/lib*.json')+glob.glob('runs/*.json')):
    for s,(k,h) in json.load(open(f))['decls'].items():
        k2='statement' if k in('axiom','thm') else k
        if g.setdefault(s,(k2,h,f))[:2]!=(k2,h): bad.setdefault((g[s][2],f),[]).append(s)
        if k=='thm': th.add(s)
        elif k=='axiom': ax[s]=f
print('names',len(g),'theorems',len(th),'different:',{k:(len(v),v[:3]) for k,v in bad.items()},'open assumptions',len(set(ax)-th))
