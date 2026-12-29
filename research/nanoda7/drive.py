#!/usr/bin/env python3
"""drive.py [TARGET] : does the runs of plan.json, restartable; then closes the books for TARGET (default Chess.reachable_card_lines) in closing.txt.
SLOTS (2) runs at the same time, if there is memory: a run starts only if MemAvailable is above its limit + what the running ones may still grow + 500 MB.
Limits: MAX (3600) MB; a run above its limit is repeated with 1.5 times the limit up to MAX, then divided into two halves (still without circles);
a single theorem gets up to MAX1 (6000) MB. Killed from outside: tried again (up to 6 times). Refused by nanoda: runs/NAME.json.failed stays, reported,
not repeated. TMAX (0 = none): end after this many hours, no new runs. `touch stop` : no new runs. State: state.json, log: logs/drive.log."""
import json,os,subprocess,sys,time,glob,fcntl
B='/home/claude/r3/tracks/nanoda7'; os.chdir(B)
lk=open('drive.lock','w')
try: fcntl.flock(lk,fcntl.LOCK_EX|fcntl.LOCK_NB)
except OSError: sys.exit('already running')
T=sys.argv[1] if len(sys.argv)>1 else 'Chess.reachable_card_lines'
SL=int(os.environ.get('SLOTS','2')); MAX=int(os.environ.get('MAX','3600')); MAX1=int(os.environ.get('MAX1','6000')); TM=float(os.environ.get('TMAX','0')); FL=int(os.environ.get('LIMIT','0'))
MINA=int(os.environ.get('MINA','3500'))  # nothing starts below this MemAvailable (MB)
t0=time.time()
def log(s):
    with open('logs/drive.log','a') as f: f.write(time.strftime('%F %T ')+s+'\n')
def avail():
    for l in open('/proc/meminfo'):
        if l.startswith('MemAvailable'): return int(l.split()[1])//1024
def rss(p):  # largest private memory in the process group below p
    a=0; st=[p]
    while st:
        q=st.pop()
        try:
            for l in open(f'/proc/{q}/status'):
                if l.startswith('RssAnon'): a+=int(l.split()[1])//1024
            st+=[int(x) for x in open(f'/proc/{q}/task/{q}/children').read().split()]
        except OSError: pass
    return a
S=json.load(open('state.json')) if os.path.exists('state.json') else {'limit':{},'split':{},'tries':{}}
def save(): json.dump(S,open('state.json.t','w')); os.replace('state.json.t','state.json')
def expand(o):
    if o['name'] in S['split']: return [y for x in S['split'][o['name']] for y in expand(x)]
    return [o]
todo=[y for o in json.load(open(os.environ.get('PLAN','plan.json'))) for y in expand(o)]
fin=lambda n: os.path.exists(f'runs/{n}.json')
todo=[o for o in todo if not fin(o['name'])]
for o in todo:  # given up for memory (empty record): once more, now perhaps with more memory
    ff=f'runs/{o["name"]}.json.failed'
    if os.path.exists(ff) and os.path.getsize(ff)<5: os.unlink(ff); S['tries'].pop(o['name'],None)
bad=[o['name'] for o in todo if os.path.exists(f'runs/{o["name"]}.json.failed')]; todo=[o for o in todo if o['name'] not in bad]
lim=lambda o: FL or S['limit'].get(o['name'],o['limit'])
log(f'start: {len(todo)} runs, refused before: {bad}')
run=[]
def start(o):
    f=open(f'logs/{o["name"]}.run','w')
    p=subprocess.Popen(['python3','run.py',o['name'],str(lim(o)),'--']+o['mods']+['--check=',f'--roots=groups/{o["name"]}.txt','--'],stdout=f,stderr=subprocess.STDOUT,env=dict(os.environ,TRY='6'))
    run.append((o,p,time.time()))
def halves(o):
    L=open(f'groups/{o["name"]}.txt').read().split('\n')[:-1]; k=len(L)//2; r=[]
    for x,l in (('a',L[:k]),('b',L[k:])):
        q=dict(o,name=o['name']+x,n=len(l),est=o['est']//2); open(f'groups/{q["name"]}.txt','w').write(''.join(y+'\n' for y in l)); r.append(q)
    return r
def end(o,t):
    n=o['name']; ff=f'runs/{n}.json.failed'
    if fin(n):
        r=json.load(open(f'runs/{n}.json')); c=sum(r[x]['cpu'] for x in('export','scan','nanoda'))
        log(f'{n}: ACCEPTED, theorems {o["n"]}, {r["bytes"]/1e6:.0f} MB, CPU {c:.0f} s, elapsed {time.time()-t:.0f} s, nanoda {r["nanoda"]["peak_anon_mb"]} MB'); return
    m=json.load(open(ff))['nanoda'] if os.path.exists(ff) else None
    if m and m['killed']:
        os.unlink(ff); l=lim(o); top=MAX if o['n']>1 else MAX1
        if l<top and not FL: S['limit'][n]=min(top,l*3//2); log(f'{n}: above {l} MB, again with {S["limit"][n]}'); todo.append(o)
        elif o['n']>1: S['split'][n]=halves(o); log(f'{n}: above {l} MB, divided'); todo.extend(S['split'][n])
        else: bad.append(n); open(ff,'w').write('{}'); log(f'{n}: one theorem, above {l} MB, GIVEN UP')
        save(); return
    if m and m['exit']!=-9: bad.append(n); log(f'{n}: REFUSED: {m["output"][-300:]} {m["stderr"][-300:]}'); return
    if m: os.unlink(ff)
    k=S['tries'][n]=S['tries'].get(n,0)+1; save()
    if k<6: log(f'{n}: ended from outside or export failed ({open(f"logs/{n}.run").read()[-200:]!r}), again'); todo.append(o)
    else: bad.append(n); open(ff,'w').write('{}'); log(f'{n}: failed {k} times, GIVEN UP')
last=0
while todo or run:
    for x in list(run):
        if x[1].poll() is not None: run.remove(x); end(x[0],x[2]); last=0
    stop=os.path.exists('stop') or (TM and time.time()-t0>TM*3600)
    if stop and not run: log('stopped'); sys.exit(2)
    if todo and not stop and len(run)<SL and time.time()-last>15:
        grow=sum(max(0,lim(o)-rss(p.pid)) for o,p,_ in run)
        free=int(subprocess.run(['df','--output=avail','-BG','/home'],capture_output=True,text=True).stdout.split()[-1][:-1])
        for o in todo:
            if avail()>max(MINA,lim(o)+grow+500) and free>4: todo.remove(o); start(o); last=time.time(); break
    time.sleep(1)
log(f'plan finished, not accepted: {bad}')
if bad: sys.exit(1)
if os.environ.get('NOCLOSE'): sys.exit(0)
sys.path.insert(0,B)
from need import runs   # without the runs of skip.txt
fs=runs()
# only runs that the target needs: else a run of another stage with open assumptions would keep the books open
ax={f:json.load(open(f))['decls'] for f in fs}; by={}
for f in fs:
    for s,(k,h) in ax[f].items():
        if k=='thm': by.setdefault(s,f)
need,st=set(),[by[T]] if T in by else []
while st:
    f=st.pop()
    if f in need: continue
    need.add(f); st+=[by[s] for s,(k,h) in ax[f].items() if k=='axiom' and s in by]
fs=sorted(need) or fs; del ax
r=subprocess.run(['python3','-I','ledger.py','close',T]+fs,capture_output=True,text=True)
open(f'closing_{T.split(".")[-1]}.txt','w').write(r.stdout+r.stderr); log('closing: '+(r.stdout+r.stderr)[:600])
