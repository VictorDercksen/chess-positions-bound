import json
d=json.load(open('/home/claude/r3/tracks/table/forlean/tableA.json')); P=d['pawnF']
c={}
for l in open('/home/claude/r3/tracks/lean5/tabA1.txt'):
    s=l.split(); c[tuple(map(int,s[:4]))]=int(s[4])
G=[0]*31
for n in range(31):
    for a in range(9):
        for b in range(9):
            for f in range(min(a,b)+1):
                cap=min(38+f-2*a-2*b-n,16-a-b)
                if cap>=0 and n+a+b<=30: G[n]+=P[a][b][f]*c[n,a,b,cap]
Z=40;B=80;X=1<<B
sg=lambda x:(x>0)-(x<0)
vals=[]
for mf in range(8):
    for mr in range(8):
        tot=0
        for df in range(4):
            for dr in range(8):
                if abs(mf-df)<=1 and abs(mr-dr)<=1: continue
                near=lambda f,r:(max(abs(f-df),abs(r-dr))==1) or abs(f-df)*abs(r-dr)==2
                R=[1]*9
                for f in range(8):
                    for r in range(8):
                        if (f,r)==(mf,mr): continue
                        x,y=f-mf,r-mr
                        i=8 if not(x==0 or y==0 or abs(x)==abs(y)) else (sg(x)+1)*3+sg(y)+1
                        if x and y and abs(x)!=abs(y): i='r'
                        i=8 if i=='r' else {0:0,1:1,2:2,3:3,5:4,6:5,7:6,8:7}[i]
                        if (f,r)==(df,dr): continue
                        k=abs(x)*abs(y)==2
                        R[i]+=R[i]<<(B*(Z+near(f,r)+k))
                A=R[8]
                for i in range(8): A*=1+((R[i]-1)<<B)
                tot+=A
        v=sum(G[n]*sum((tot>>(B*(Z*n+e)))&(X-1) for e in range(n+1,Z)) for n in range(31))
        vals.append(v)
print(vals,float(sum(vals)),sum(vals))
json.dump({'G':G,'v':vals},open('badv3.json','w'))
