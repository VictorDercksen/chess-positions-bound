#!/usr/bin/env python3
"""meas.py LIMIT_MB LOGFILE -- cmd...: runs cmd (nice 10), watches VmRSS (kills OWN child above the limit), prints a JSON line."""
import sys,subprocess,time,json,os,resource
lim=int(sys.argv[1]); log=sys.argv[2]; cmd=sys.argv[4:]
def rss(pid):
    r={}
    try:
        for l in open(f'/proc/{pid}/status'):
            k=l.split(':')[0]
            if k in('VmRSS','RssAnon','RssFile'): r[k]=int(l.split()[1])//1024
    except Exception: pass
    return r
def pre():
    os.nice(10); open('/proc/self/oom_score_adj','w').write('900')  # under memory pressure this job goes first
t=time.time(); f=open(log,'wb')
p=subprocess.Popen(cmd,stdout=f,stderr=open(log+'.err','wb'),preexec_fn=pre)
pk=pa=0; killed=False
while p.poll() is None:
    r=rss(p.pid); a=r.get('RssAnon',0); pk=max(pk,r.get('VmRSS',0)); pa=max(pa,a)
    if a>lim: p.kill(); killed=True
    time.sleep(0.2)
u=resource.getrusage(resource.RUSAGE_CHILDREN)
print(json.dumps(dict(exit=p.returncode,killed=killed,wall=round(time.time()-t,1),cpu=round(u.ru_utime+u.ru_stime,1),peak_rss_mb=pk,peak_anon_mb=pa)))
sys.exit(0 if p.returncode==0 and not killed else 1)
