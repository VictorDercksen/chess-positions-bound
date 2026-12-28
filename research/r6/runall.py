#!/usr/bin/env python3
# runall.py [-n] target... : compiles the modules of ChessBound that the targets need and that are missing or older than their sources,
# one process at a time, at most LIM GB (default 4). Restartable. -n: only list. Log: .lake/build/r7.log, state: .lake/build/r7.json
import subprocess,sys,time,os,ctypes,json,hashlib,re
R='/home/claude/wt-r6/'; S=R+'ChessBound/'; B=R+'.lake/build/lib/lean'; LOG=R+'.lake/build/r7.log'; ST=R+'.lake/build/r7.json'
SO=R+'.lake/build/lib/libR7Native.so'
env=dict(os.environ,PATH='/home/claude/toolchain/lean-4.37.1-linux/bin:'+os.environ['PATH'],MIMALLOC_PURGE_DELAY='0',LEAN_PATH=B,R5LOG=R+'.lake/build/r7.steps',
 GLIBC_TUNABLES='glibc.malloc.hugetlb=1:glibc.malloc.mmap_threshold=1000000000:glibc.malloc.trim_threshold=4000000000:glibc.malloc.top_pad=67108864')
libc=ctypes.CDLL(None,use_errno=True)
class IOV(ctypes.Structure): _fields_=[('b',ctypes.c_void_p),('l',ctypes.c_size_t)]
def pageout(pid):
    fd=libc.syscall(434,pid,0)
    for l in open(f'/proc/{pid}/maps'):
        if '.olean' in l:
            a,b=[int(x,16) for x in l.split()[0].split('-')]; v=IOV(a,b-a); libc.syscall(440,fd,ctypes.byref(v),1,21,0)
    os.close(fd)
lim=float(os.environ.get('LIM','4.0'))
st=json.load(open(ST)) if os.path.exists(ST) else {}
src={}; imp={}; key={}
def load(m):
    if m in src: return
    t=open(S+m+'.lean').read(); src[m]=hashlib.sha1(t.encode()).hexdigest()
    imp[m]=re.findall(r'^import ChessBound\.(\w+)',t,re.M)
    for i in imp[m]: load(i)
def data(t):  # machine files read by the generated modules
    return ''.join(hashlib.sha1(open(R+f'research/r6/{f}_{x}.txt','rb').read()).hexdigest() for x in re.findall(r'"(\w+)"',t) for f in ('mach','u8') if os.path.exists(R+f'research/r6/{f}_{x}.txt'))
OLD=re.compile(r'^R7')  # modules before R7 are taken as they are
def k(m):
    if m in key: return key[m]
    if not OLD.match(m): key[m]=m; return m
    t=open(S+m+'.lean').read()
    key[m]=hashlib.sha1((src[m]+data(t)+''.join(sorted(k(i) for i in imp[m]))).encode()).hexdigest(); return key[m]
order=[]; seen=set()
def visit(m):
    if m in seen: return
    seen.add(m)
    for i in imp[m]: visit(i)
    order.append(m)
sys.setrecursionlimit(10000)
a=sys.argv[1:]; dry='-n' in a; a=[x for x in a if x!='-n']
for m in a: load(m)
for m in a: visit(m)
todo=[m for m in order if OLD.match(m) and not (os.path.exists(f'{B}/ChessBound/{m}.olean') and st.get(m)==k(m))]
if dry: print(len(todo),' '.join(todo)); sys.exit()
def log(s):
    with open(LOG,'a') as f: f.write(s+'\n')
if 'R7Native' in todo: subprocess.run(['bash',R+'research/r6/native.sh'],check=True); st['R7Native']=k('R7Native'); todo.remove('R7Native')
log(f'start {time.strftime("%F %T")} {len(todo)} modules')
bad=set()
def run(m):
    o=f'{B}/ChessBound/{m}.olean'
    if os.path.islink(o): os.unlink(o)
    t=time.time(); p=subprocess.Popen(['nice','-n','10','lean']+(['--load-dynlib='+SO] if os.path.exists(SO) else [])+['-o',o+'.tmp',S+m+'.lean'],cwd=R,env=env,stdout=open(LOG,'a'),stderr=subprocess.STDOUT); pk=0; last=0
    while p.poll() is None:
        try:
            for l in open(f'/proc/{p.pid}/status'):
                if l.startswith('VmRSS'):
                    x=int(l.split()[1])/1e6
                    if x>lim-1 and time.time()-last>4: pageout(p.pid); last=time.time(); break
                    pk=max(pk,x)
                    if x>lim: log(f'KILL {m} {x}'); p.kill()
        except Exception: pass
        time.sleep(0.1)
    log(f'{m}: {time.time()-t:.0f} s, peak {pk:.2f} GB, rc {p.returncode}, {os.path.getsize(o+".tmp")/1e6 if p.returncode==0 else 0:.1f} MB')
    if p.returncode: return p.returncode
    os.replace(o+'.tmp',o); st[m]=k(m); json.dump(st,open(ST+'.t','w')); os.replace(ST+'.t',ST); return 0
for m in todo:
    if any(i in bad for i in imp[m]): bad.add(m); log(f'skipped {m}'); continue
    f=os.statvfs(B); free=f.f_bavail*f.f_frsize/1e9
    if free<2: log(f'stopped, only {free:.1f} GB free'); sys.exit(1)
    # a second try when the process was killed (memory)
    if run(m) and (st.get(m)!=k(m)) and run(m): bad.add(m)
log(f'done {time.strftime("%F %T")}, not compiled: {" ".join(sorted(bad)) or "none"}')
