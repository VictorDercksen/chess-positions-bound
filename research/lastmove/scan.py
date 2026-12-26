from lp2 import *
import itertools
def ev(side,t):
    try: return (tot(A,Dside(t)[0])/ex).mean() if side=='D' else (tot(Mside(t)[0],B)/ex).mean()
    except Exception as e: return 9
b={'D':(1,.534,.529,.763),'M':(1,.548,.534,.751)}
for side in 'DM':
    base=b[side]; res=[]
    for x in(1/1.3,1,1.3):
        for s in(.7,1,1.2):
            for dh in (1,):
                if x==1 and s==1: continue
                t=[term(*base),term(x,base[1]*s,base[2]*s,min(1.1,base[3]*s**.6))]
                res.append((round(ev(side,t),4),round(x,3),s))
    print(side,2,sorted(res),flush=True)
    res=[]
    for x,s,s2 in itertools.product((1.2,1.4),(.65,1,),(1,.7,1.2)):
        t=[term(base[0],base[1]*s2,base[2]*s2,base[3]*s2**.6),term(x,base[1]*s,base[2]*s,base[3]*s**.6),term(1/x,base[1]*s,base[2]*s,base[3]*s**.6)]
        res.append((round(ev(side,t),4),x,s,s2))
    print(side,3,sorted(res)[:6],flush=True)
