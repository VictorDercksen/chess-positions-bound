#!/usr/bin/env python3
# runep.py [-n] target... (runall.py for the modules E7*, worktree wt-r6e; all other modules are taken as they are, their oleans are links to wt-r6)
# usage : compiles the modules of ChessBound that the targets need and that are missing or older than their sources,
# at most two processes, each at most LIM GB (default 4). Restartable. -n: only list. Log: .lake/build/r7.log, state: .lake/build/r7.json
# The second process starts only when there is memory for it (`room`): peak it needs + what the first one may still grow + 1 GB below MemAvailable; while the other
# job on this machine holds /tmp/r6t.lock the peaks are taken with all mapped files. Memory short: the younger process is stopped and its module queued again.
# One lock per module (.lake/build/locks), so two drivers cannot compile the same module. SLOTS=1: one process.
# touch .lake/build/e7.stop : ends when the running modules are done. SIGTERM: stops its own processes and ends.
import subprocess,sys,time,os,ctypes,json,hashlib,re,signal,fcntl
R='/home/claude/wt-r6e/'; S=R+'ChessBound/'; B=R+'.lake/build/lib/lean'; LOG=R+'.lake/build/e7.log'; ST=R+'.lake/build/e7.json'
SO='/home/claude/wt-r6/.lake/build/lib/libR7Native.so'
env=dict(os.environ,PATH='/home/claude/toolchain/lean-4.37.1-linux/bin:'+os.environ['PATH'],MIMALLOC_PURGE_DELAY='0',LEAN_PATH=B,R5LOG=R+'.lake/build/e7.steps',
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
    return ''.join(hashlib.sha1(open(R+f'research/r6/{f}_{x}.txt','rb').read()).hexdigest() for x in re.findall(r'"(\w+)"',t) for f in ('mach','u8','m13') if os.path.exists(R+f'research/r6/{f}_{x}.txt'))
OLD=re.compile(r'^(E7|R8|R9|HomePawn)')  # modules before R7 are taken as they are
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
a=sys.argv[1:]; dry='-n' in a; a=[x for x in a if x not in('-n','-m')]
for m in a: load(m)
for m in a: visit(m)
if '-m' in sys.argv:  # takes over modules compiled by hand: olean newer than the source and than the oleans of the imports
    T=lambda m: os.path.getmtime(f'{B}/ChessBound/{m}.olean'); done=set()
    for m in order:
        o=f'{B}/ChessBound/{m}.olean'
        if OLD.match(m) and os.path.exists(o) and T(m)>os.path.getmtime(S+m+'.lean') and all(not OLD.match(i) or i in done and T(m)>T(i) for i in imp[m]): done.add(m); st[m]=k(m)
    json.dump(st,open(ST,'w')); print(len(done),' '.join(sorted(done))); sys.exit()
todo=[m for m in order if OLD.match(m) and not (os.path.exists(f'{B}/ChessBound/{m}.olean') and st.get(m)==k(m))]
if dry: print(len(todo),' '.join(todo)); sys.exit()
def log(s):
    with open(LOG,'a') as f: f.write(s+'\n')
STOP=R+'.lake/build/e7.stop'; LK=R+'.lake/build/locks/'; PK=R+'.lake/build/e7.peaks'; os.makedirs(LK,exist_ok=True)
if os.path.exists(STOP): os.unlink(STOP)
if 'R7Native' in todo: subprocess.run(['bash',R+'research/r6/native.sh'],check=True); st['R7Native']=k('R7Native'); todo.remove('R7Native')
log(f'start {time.strftime("%F %T")} {len(todo)} modules')
cls=lambda m: re.sub(r'\d','#',m)
peaks=json.load(open(PK)) if os.path.exists(PK) else {}   # class -> [peak of RssAnon, peak of VmRSS]
def need(m,full):
    p=peaks.get(cls(m)) or [2.6,3.6]; return p[1] if full else p[0]+0.3
def save(m):
    with open(ST+'.lock','w') as l:   # other drivers write the same file
        fcntl.flock(l,fcntl.LOCK_EX); d=json.load(open(ST)) if os.path.exists(ST) else {}
        d[m]=k(m); json.dump(d,open(ST+'.t','w')); os.replace(ST+'.t',ST); st[m]=d[m]
def avail():
    for l in open('/proc/meminfo'):
        if l.startswith('MemAvailable'): return int(l.split()[1])/1e6
def other():  # what the Lean processes of the queue of wt-r6 may still grow (GB)
    try:
        q=open('/home/claude/wt-r6/.lake/build/runall.pid').read().strip()
        if b'runall.py' not in open(f'/proc/{q}/cmdline','rb').read(): return 0
        g=0; n=0
        for c in open(f'/proc/{q}/task/{q}/children').read().split():
            n+=1; g+=max(0.2,3.3-int(re.search(r'RssAnon:\s*(\d+)',open(f'/proc/{c}/status').read())[1])/1e6)
        return g if n else 3.3
    except (OSError,TypeError): return 0
def held(p='/tmp/r6t.lock'):  # another job holds the lock
    if not os.path.exists(p): return False
    with open(p) as f:
        try: fcntl.flock(f,fcntl.LOCK_EX|fcntl.LOCK_NB); return False
        except OSError: return True
class Job:
    def __init__(s,m,lk):
        s.m,s.lk,s.o,s.t=m,lk,f'{B}/ChessBound/{m}.olean',time.time()
        if os.path.islink(s.o): os.unlink(s.o)
        s.out=open(LK+m+'.out','w+')
        s.p=subprocess.Popen(['nice','-n','10','lean']+(['--load-dynlib='+SO] if os.path.exists(SO) else [])+['-o',s.o+'.tmp',S+m+'.lean'],cwd=R,env=env,stdout=s.out,stderr=subprocess.STDOUT)
        s.pk=s.pa=s.a=0.; s.last=0; s.again=False
    def look(s):
        try: d=dict(l.split(':',1) for l in open(f'/proc/{s.p.pid}/status'))
        except OSError: return
        if 'VmRSS' not in d: return
        x=int(d['VmRSS'].split()[0])/1e6; s.a=int(d['RssAnon'].split()[0])/1e6
        s.pk=max(s.pk,x); s.pa=max(s.pa,s.a)
        # most of the pages above `own` belong to mapped .olean files: give them back first, stop the process only if this does not help
        if x>lim-1 and time.time()-s.last>4 or x>lim-0.15:
            try: pageout(s.p.pid)
            except Exception: pass
            s.last=time.time()
            try: x=int(re.search(r'VmRSS:\s*(\d+)',open(f'/proc/{s.p.pid}/status').read())[1])/1e6
            except Exception: return
            if x>lim: log(f'KILL {s.m} {x}'); s.p.kill()
    def end(s):
        s.out.seek(0); t=s.out.read(); s.out.close(); os.unlink(LK+s.m+'.out')
        rc=s.p.returncode; ok=rc==0
        if t: log(t.rstrip())
        log(f'{s.m}: {time.time()-s.t:.0f} s, peak {s.pk:.2f} GB, own {s.pa:.2f} GB, rc {rc}, {os.path.getsize(s.o+".tmp")/1e6 if ok else 0:.1f} MB'+(' (stopped for memory, queued again)' if s.again else ''))
        if ok:
            os.replace(s.o+'.tmp',s.o); save(s.m); c=cls(s.m); q=peaks.get(c,[0,0])
            peaks[c]=[max(q[0],s.pa),max(q[1],s.pk)]; json.dump(peaks,open(PK+'.t','w')); os.replace(PK+'.t',PK)
        s.lk.close(); return ok
run=[]; bad=set(); tries={}; wait={}; young=0; freeT=0
def stop(*_):
    for j in run: j.p.kill()
    log('stopped by a signal'); os._exit(1)
signal.signal(signal.SIGTERM,stop)
def lock(m):
    f=open(LK+m,'w')
    try: fcntl.flock(f,fcntl.LOCK_EX|fcntl.LOCK_NB); return f
    except OSError: f.close(); return None
def room(m):
    if not run: return avail()>need(m,False)+0.6+other()
    j=run[0]; h=held() or time.time()-freeT<60
    grow=max(0,(peaks.get(cls(j.m)) or [2.6,3.6])[0]-j.a)
    return avail()>need(m,h)+grow+1.0+other()
slots=int(os.environ.get('SLOTS','2')); full=False
while True:
    if held(): freeT=time.time()
    for j in list(run):
        j.look()
        if j.p.poll() is not None:
            run.remove(j)
            if j.end(): todo.remove(j.m)
            elif j.p.returncode==-9: young=time.time(); log(f'{j.m} killed (memory), queued again')
            elif not j.again:
                tries[j.m]=tries.get(j.m,0)+1
                if tries[j.m]>1: bad.add(j.m); todo.remove(j.m)
    if len(run)==2 and avail()<0.6:
        j=max(run,key=lambda j:j.t); j.again=True; j.p.kill(); young=time.time()
    ch=True
    while ch:
        ch=False
        for m in list(todo):
            if any(i in bad for i in imp[m]): bad.add(m); todo.remove(m); log(f'skipped {m}'); ch=True
    if os.path.exists(STOP):
        if not run: log('stopped by e7.stop'); break
    elif len(run)<slots and time.time()-young>60:
        f=os.statvfs(B)
        if f.f_bavail*f.f_frsize/1e9<2:
            if not run: log('stopped, less than 2 GB free'); sys.exit(1)
        else:
            act={j.m for j in run}; T=set(todo); first=None
            for m in todo:
                if m in act or any(i in T for i in imp[m]): continue
                if not room(m):
                    # the first ready module must not wait for ever: after 5 minutes nothing overtakes it
                    if first is None: first=m; wait.setdefault(m,time.time())
                    if first==m and time.time()-wait[m]>300: break
                    continue
                l=lock(m)
                if l is None: continue
                d=json.load(open(ST)) if os.path.exists(ST) else {}
                if d.get(m)==k(m) and os.path.exists(f'{B}/ChessBound/{m}.olean'): st[m]=k(m); todo.remove(m); l.close(); break
                run.append(Job(m,l)); break
    if not todo and not run: break
    time.sleep(0.2 if run else 1)
log(f'done {time.strftime("%F %T")}, not compiled: {" ".join(sorted(bad)) or "none"}')
