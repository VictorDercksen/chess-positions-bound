#!/bin/bash
# Controls of the bookkeeping. Needs runs/lib*.json and runs/sq70.json. C = ledger.py close
cd /home/claude/r3/tracks/nanoda; C="python3 -I ledger.py close"; L=$(ls runs/lib*.json)
t(){ echo "--- $1"; shift; "$@" 2>&1 | cut -c1-300 | tail -8; }
t "0 all correct, target sq70: must close" $C Chess.R5.sq70 $L runs/sq70.json
t "1 pr70_00 accepted by nanoda under a changed assumption (value - 1): must refuse" $C Chess.R5.pr70_00 $L runs/sq70.json ctl/ctl_c_false_assumption.json
t "2 a run not accepted by nanoda: must refuse" $C Chess.R5.sq70 $L runs/sq70.json ctl/ctl_b_value_minus_1.json.failed
t "3 one library run missing: must stay open" $C Chess.R5.sq70 $(echo "$L" | grep -v lib14) runs/sq70.json
python3 -I - <<'P'
import json,copy
r=json.load(open('runs/lib01.json')); q=json.load(open('runs/sq70.json'))
# 4: circle: two records that prove each other's assumption
t=[s for s,(k,h) in r['decls'].items() if k=='thm'][:2]
for i in(0,1):
    x=copy.deepcopy(r); x['decls']={s:v for s,v in r['decls'].items() if v[0]!='axiom' and v[0]!='thm'}
    x['decls'][t[i]]=['thm',r['decls'][t[i]][1]]; x['decls'][t[1-i]]=['axiom',r['decls'][t[1-i]][1]]
    x['declarations']=len(x['decls']); x['nanoda']['output']=f"Checked {len(x['decls'])} declarations with no errors"
    json.dump(x,open(f'ctl/circle{i}.json','w'))
print('--- 4 circle, target',t[0]); open('ctl/circle.target','w').write(t[0])
# 5: one definition with another hash, 6: another file than the one that was scanned
x=copy.deepcopy(q); d='Chess.R5.cs70'; x['decls'][d][1]='00'*32; json.dump(x,open('ctl/def.json','w'))
x=copy.deepcopy(q); x['nanoda']['export_sha256']='00'*32; json.dump(x,open('ctl/file.json','w'))
P
$C "$(cat ctl/circle.target)" ctl/circle0.json ctl/circle1.json 2>&1 | tail -4
t "5 definition cs70 different in the final run and in the square" $C Chess.R5.sq70 $L ctl/def.json runs/final.json
t "6 checked file is not the scanned file" $C Chess.R5.sq70 $L ctl/file.json
