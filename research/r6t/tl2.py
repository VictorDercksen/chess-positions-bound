# tl.py cmd... : run with time and peak RSS, kill at limit MB (env LIM, default 2300); counts private memory (file pages can be dropped by the system)
import sys,os,subprocess,time,threading
lim=int(os.environ.get('LIM','2300'))
t=time.time();p=subprocess.Popen(sys.argv[1:]);pk=0;k=False
while p.poll() is None:
    try:
        q=open('/proc/%d/statm'%p.pid).read().split(); r=(int(q[1])-int(q[2]))*4//1024; pk=max(pk,r)
        if r>lim: p.kill();k=True
    except Exception: pass
    time.sleep(0.1)
print('exit',p.returncode,'KILLED-MEM' if k else '','time %.1f s peak %d MB'%(time.time()-t,pk))
sys.exit(p.returncode)
