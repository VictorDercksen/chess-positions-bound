"""for every home pawn H, number x of white captures and distribution of promoted bishops: is there a schedule?"""
import pickle,itertools
out,bad=pickle.load(open('sched1.pkl','rb'))
F='abcdefgh'
def info(C):
    """home pawn, x, promotions (colour, dark?) of free pairs"""
    H=None;P=[0,0,0,0]
    for om,be,WD,r in C:
        if r: H=('W',om) if r=='W' else ('B',be)
        dark=(F.index(om)+7)%2==0; assert dark==(F.index(be)%2==0)
        nw,nb=(2,1) if WD else (1,2)
        if not r: P[0 if dark else 1]+=nw;P[2 if dark else 3]+=nb
    return H,sum(c[2] for c in C),tuple(P)
have={}
for C in out:
    H,x,P=info(C);have.setdefault((H,x),set()).add(P)
    # exchange of colours: file stays, W<->B, x -> 4-x, square colours change (b8 dark <-> b1 light)
    H2=('B' if H[0]=='W' else 'W',H[1]);have.setdefault((H2,4-x),set()).add((P[3],P[2],P[1],P[0]))
tot=miss=0
for H in [(c,f) for c in 'WB' for f in F]:
    for x in range(5):
        # promoted men: white 8-(4-x)-[H white], black 8-x-[H black]
        pw=4+x-(H[0]=='W');pb=8-x-(H[0]=='B')
        for wd in range(3):
            for bd in range(3-wd):
                for wl in range(3):
                    for bl in range(3-wl):
                        if wd+wl>pw or bd+bl>pb: continue
                        tot+=1
                        if not any(p[0]>=wd and p[1]>=wl and p[2]>=bd and p[3]>=bl for p in have.get((H,x),())): miss+=1;print('missing',H,x,(wd,wl,bd,bl))
print('cases',tot,'missing',miss,'schedules',len(out),'failed',len(bad))
