#!/usr/bin/env python3
"""Writes RUNS.md: exact list of the accepted and refused runs with times."""
import json,glob
rows=[];t=w=0
for f in sorted(glob.glob('runs/*.json')+glob.glob('runs/*.failed')):
    r=json.load(open(f)); n=f[5:].replace('.json',''); d=r['decls'].values(); m=r['nanoda']
    a=sum(k=='axiom' for k,h in d); th=sum(k=='thm' for k,h in d)
    c=[r[x]['cpu'] for x in('export','scan','nanoda')]; t+=sum(c); w+=sum(r[x]['wall'] for x in('export','scan','nanoda'))
    rows.append(f"| {n} | {r['bytes']/1e6:.1f} | {r['declarations']} | {th} | {a} | {c[0]:.0f} | {c[1]:.0f} | {c[2]:.0f} | {m['wall']:.0f} | {m['peak_rss_mb']} | {'accepted' if m['exit']==0 else 'NOT accepted'} |")
open('RUNS.md','w').write(f'{len(rows)} runs, CPU {t/3600:.2f} h, elapsed {w/3600:.2f} h\n\n| run | MB | declarations | theorems checked | axioms (with 3 standard) | export CPU s | scan CPU s | nanoda CPU s | nanoda elapsed s | nanoda MB | result |\n|---|---|---|---|---|---|---|---|---|---|---|\n'+'\n'.join(rows)+'\n')
print(rows and len(rows),t,w)
