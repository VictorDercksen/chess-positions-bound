# 8x8: structure of single macrostates. Random pawn placements, few pieces.
import random,subprocess,os,sys
random.seed(7)
env=dict(os.environ,SINGLE='1')
def one(pc,np):
    while True:
        b=[['.']*8 for _ in range(8)]
        sq=[(r,f) for r in range(1,7) for f in range(8)];random.shuffle(sq)
        for i,(r,f) in enumerate(sq[:2*np]):b[r][f]='P' if i<np else 'p'
        free=[(r,f) for r in range(8) for f in range(8) if b[r][f]=='.'];random.shuffle(free)
        for c,(r,f) in zip(pc,free):b[r][f]=c
        return '/'.join(''.join(x) for x in b[::-1])
for pc,np,reps in [('Kk',8,40),('KkBb',8,8),('KkNn',8,8),('KkRr',8,8),('KkBb',5,8),('KkRr',5,6),('KkNn',5,6),('KkQq',5,4)]:
    for i in range(reps):
        fen=one(pc,np)
        o=subprocess.run(['./macro64','8','8',fen,'N','0','0','s64'],env=env,capture_output=True,text=True).stdout
        l=open('out/s64.mac').read().split()
        d={l[j]:l[j+1] for j in range(5,len(l)-1) if l[j] in('V','live','giant','nscc','L1')}
        k=l.index('nscc');sizes=[int(x.split(':')[0]) for x in l[k+2:k+7]]
        cyc=int([x for x in o.split() if x.startswith('cyc=')][0][4:])
        print(pc,np,fen,'V',d['V'],'live/V %.4f'%(int(d['live'])/int(d['V'])),'giant/live %.4f'%(int(d['giant'])/max(1,int(d['live']))),'nscc',d['nscc'],'top',sizes,flush=True)
