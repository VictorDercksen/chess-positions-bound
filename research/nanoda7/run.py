#!/usr/bin/env python3
"""run.py NAME LIMIT_MB [--keep] -- arguments of modexport: export, scan, nanoda, record in runs/NAME.json. One process at a time."""
import sys,os,json,subprocess,hashlib,time
B='/home/claude/r3/tracks/nanoda7'; T='/home/claude/toolchain/lean-4.37.1-linux/bin'
name,lim=sys.argv[1:3]; keep='--keep' in sys.argv[3:sys.argv.index('--')]; args=sys.argv[sys.argv.index('--')+1:]
os.chdir(B); os.environ.update(LEAN_PATH='/home/claude/wt-r6j/.lake/build/lib/lean',PATH=T+':'+os.environ['PATH'],LEAN_ABORT_ON_PANIC='1')
ex=f'tmp/{name}.export'; js=f'tmp/{name}.scan'; out=f'{"ctl" if name.startswith("ctl") else "runs"}/{name}.json'
def step(what,log,cmd):
    r=subprocess.run(['python3','meas.py',lim,log,'--']+cmd,stdout=subprocess.PIPE,text=True)
    m=json.loads(r.stdout.strip().splitlines()[-1]); print(name,what,json.dumps(m),flush=True)
    if m['exit']==-9 and not m['killed'] and int(os.environ.get('TRY','0'))<6:  # killed from outside (memory): again later
        os.environ['TRY']=str(int(os.environ.get('TRY','0'))+1); print(name,'killed from outside, again in 3 minutes',flush=True); time.sleep(180)
        os.execvp('python3',['python3']+sys.argv)
    return m
mut=[x[9:].split(':') for x in sys.argv[3:sys.argv.index('--')] if x.startswith('--mutate=')]
res={'args':args,'time':time.strftime('%F %T')}
try:
    res['export']=step('export',ex,['./modexport']+args)
    if res['export']['exit']!=0: sys.exit(1)
    for old,new in mut: # controls: change one number in the export
        assert name.startswith('ctl')
        b=open(ex,'rb').read(); a='"natVal":"%s"}'%old; assert b.count(a.encode())==1,b.count(a.encode())
        open(ex,'wb').write(b.replace(a.encode(),('"natVal":"%s"}'%new).encode())); res['mutated']=mut; print(name,'changed',old[:20],'to',new[:20])
    size=os.path.getsize(ex)
    res['scan']=step('scan',f'logs/{name}.scan.log',['python3','-I','ledger.py','scan',ex,js])
    if res['scan']['exit']!=0: sys.exit(1)
    r=json.load(open(js)); r.update(res,bytes=size)
    ax=[s for s,(k,h) in r['decls'].items() if k=='axiom']
    th=[s for s,(k,h) in r['decls'].items() if k=='thm']
    print(name,f'{size/1e6:.1f} MB, declarations {r["declarations"]}, theorems {len(th)}, axioms {len(ax)}, expressions {r["expressions"]}, digits {r["digits"]}',flush=True)
    cfg=dict(export_file_path=f'{B}/{ex}',use_stdin=False,permitted_axioms=ax,unpermitted_axiom_hard_error=True,nat_extension=True,
        string_extension=True,num_threads=1,stack_size_bytes=1<<30,print_success_message=True)
    json.dump(cfg,open(f'tmp/{name}.cfg','w'))
    m=step('nanoda',f'logs/{name}.nanoda.log',['nanoda_bin',f'tmp/{name}.cfg'])
    o=open(f'logs/{name}.nanoda.log').read(); er=open(f'logs/{name}.nanoda.log.err').read()
    f=hashlib.sha256()
    with open(ex,'rb') as g:
        while b:=g.read(1<<22): f.update(b)
    m.update(output=o[-2000:],stderr=er[-3000:],export_sha256=f.hexdigest(),version='nanoda_bin 0.4.31')
    r['nanoda']=m; good=m['exit']==0 and o.startswith('Checked ')
    json.dump(r,open(out if good else out+'.failed','w'))
    print(name,'ACCEPTED' if good else 'NOT ACCEPTED',o.strip()[:200],er.strip()[:600],flush=True)
    sys.exit(0 if good else 1)
finally:
    if not keep:
        for p in(ex,js,f'tmp/{name}.cfg',ex+'.err'):
            if os.path.exists(p): os.remove(p)
