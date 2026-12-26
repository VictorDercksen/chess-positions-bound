#!/usr/bin/env python3
# usage: lim.py file.lean [limit_kb]; time and peak RSS of one Lean process, killed above the limit
import subprocess,sys,time,os,resource
env=dict(os.environ,PATH='/home/claude/toolchain/lean-4.37.1-linux/bin:'+os.environ['PATH'])
lp="/home/claude/wt-r3/.lake/build/lib/lean:/tmp/k2"
env['LEAN_PATH']=lp; lim=int(sys.argv[2]) if len(sys.argv)>2 else 3900000
t=time.time(); p=subprocess.Popen(['lean']+sys.argv[1:2]+sys.argv[3:],cwd='/home/claude/wt-r3',env=env); pk=0
while p.poll() is None:
    try:
        for l in open(f'/proc/{p.pid}/status'):
            if l.startswith('VmHWM'): pk=max(pk,int(l.split()[1]))
            if l.startswith('VmRSS') and int(l.split()[1])>lim: print('KILL');p.kill()
    except Exception: pass
    time.sleep(0.05)
r=resource.getrusage(resource.RUSAGE_CHILDREN)
print(f'wall {time.time()-t:.1f}s user {r.ru_utime:.1f} sys {r.ru_stime:.1f} peak {pk/1e6:.2f} GB rc {p.returncode}')
