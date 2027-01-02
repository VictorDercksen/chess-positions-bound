s=open('/home/claude/wt-r6/ChessBound/R7Cfg.lean').read(); L={}
for nm in ('rkE7','rkI7'):
    t=s[s.index('def '+nm):]; t=t[t.index(':=')+2:]; t=t[:t.index(']]]')+3]; L[nm]=eval(t.strip())
mx={}; z={}
for l in open('needR.txt'):
    q,a,b,n,x=l.split(); q,a,b,n=map(int,(q,a,b,n)); f=L['rkI7' if q else 'rkE7'][a][b][n]; r=float(x)/max(f,1e-9); z.setdefault((q,a,b),{})[n]=round(r,3)
for k,v in z.items(): print(k,v)
