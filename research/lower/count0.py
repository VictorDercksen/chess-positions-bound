from cnt import *
from itertools import combinations,product
import sys
def sq(s): return (int(s[1])-1)*8+ord(s[0])-97
dark=lambda s:(s%8+s//8)%2==0
WINDOW=lambda n: True
def caps(me,nsq,orth):
    """contents of the squares next to a king of colour me: list of (slider set, summary)"""
    opts=[]
    for s,o in zip(nsq,orth):
        l=[((me,k),k=='Q' or k==('R' if o else 'B')) for k in 'QRNB']+[((1-me,'N'),False),((1-me,'B' if o else 'R'),False)]
        opts.append((dark(s),l))
    out=defaultdict(int)
    for c in product(*[range(6)]*3):
        s=EMPTY;I=[]
        for i,j in enumerate(c):
            d,l=opts[i];m,sl=l[j];s=add(s,m[0],m[1],d)
            if sl: I.append(i)
        if ok(s): out[tuple(I),s]+=1
    return out
def main(window=True,gad=True):
    A=caps(0,[sq('b1'),sq('a2'),sq('b2')],[1,1,0]);B=caps(1,[sq('b8'),sq('a7'),sq('b7')],[1,1,0])
    ma=[sq('c1'),sq('a3'),sq('c3')];mb=[sq('c8'),sq('a6'),sq('c6')]
    zb=[sq('b3'),sq('c2')];zw=[sq('b6'),sq('c7')]  # no black knight on zb, no white knight on zw
    Z={EMPTY:1}
    for s in zb: Z=conv(Z,square([None]+[o for o in ALL if o!=(1,'N')],dark(s)))
    for s in zw: Z=conv(Z,square([None]+[o for o in ALL if o!=(0,'N')],dark(s)))
    def expand(A):
        """indicator(some m_i empty, i in slider set) = - sum over nonempty K of (-1)^|K| [m_K empty]"""
        R=defaultdict(lambda: defaultdict(int))
        for (I,s),v in A.items():
            if not gad: R[0][s]+=v;continue
            for r in range(1,len(I)+1):
                R[r][s]-=(-1)**r*v*comb(len(I),r)  # all m_i have the same square colour, only |K| matters
        return R
    EA,EB=expand(A),expand(B);used={0,56,1,8,9,57,48,49}|set(zb)|set(zw)
    plain=[s for s in range(64) if s not in used];tot=0
    D0=sum(map(dark,plain));L0=len(plain)-D0;b=badwin();bbb=rconv(b,b)  # both designated windows f1-h4, f5-h8 bad
    AZ={k:conv(v,Z) for k,v in EA.items()}
    for ka,sa in AZ.items():
        for kb,sb in EB.items():
            D=D0-ka;L=L0-kb   # m-squares of a1 are dark, those of a8 light
            pos=defaultdict(int,region(D,L))
            if window:
                for k,v in rconv(bbb,region(D-12,L-12)).items(): pos[k]-=v
            tot+=finish(conv(sa,sb),pos)
    return 2*tot
if __name__=='__main__':
    N=main();N0=N;print('V0 =',N,'%.4e'%N);print('without window condition %.4e'%main(window=False));print('without tempo and window %.4e'%main(False,False))
