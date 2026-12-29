#!/usr/bin/env python3
# le6.py module... : compile modules of wt-r6 one after the other (one process, limit LIM GB, default 4.0)
import subprocess,sys,time,os,ctypes
B='/home/claude/wt-r6/.lake/build/lib/lean'
env=dict(os.environ,PATH='/home/claude/toolchain/lean-4.37.1-linux/bin:'+os.environ['PATH'],MIMALLOC_PURGE_DELAY='0')
env['LEAN_PATH']=B
libc=ctypes.CDLL(None,use_errno=True)
class IOV(ctypes.Structure): _fields_=[('b',ctypes.c_void_p),('l',ctypes.c_size_t)]
def pageout(pid):
    fd=libc.syscall(434,pid,0); n=0
    for l in open(f'/proc/{pid}/maps'):
        if '.olean' in l:
            a,b=[int(x,16) for x in l.split()[0].split('-')]; v=IOV(a,b-a)
            n+=max(libc.syscall(440,fd,ctypes.byref(v),1,21,0),0)
    os.close(fd); return n
r='/home/claude/wt-r6/'; lim=float(os.environ.get('LIM','4.0'))
for m in sys.argv[1:]:
    src=m if m.endswith('.lean') else r+'ChessBound/'+m+'.lean'; o=None if m.endswith('.lean') else B+'/ChessBound/'+m+'.olean'
    if o and os.path.islink(o): os.unlink(o)
    t=time.time(); p=subprocess.Popen(['nice','-n','10','lean']+(['-o',o+'.tmp'] if o else [])+[src],cwd=r,env=env); pk=0; last=0
    while p.poll() is None:
        try:
            for l in open(f'/proc/{p.pid}/status'):
                if l.startswith('VmRSS'):
                    x=int(l.split()[1])/1e6
                    if x>lim-1 and time.time()-last>4: pageout(p.pid); last=time.time(); break
                    pk=max(pk,x)
                    if x>lim: print('KILL',m,x,flush=True); p.kill()
        except Exception: pass
        time.sleep(0.1)
    print(f'{m}: {time.time()-t:.0f} s, peak {pk:.2f} GB, rc {p.returncode}',flush=True)
    if p.returncode: sys.exit(1)
    if o: os.replace(o+'.tmp',o)
