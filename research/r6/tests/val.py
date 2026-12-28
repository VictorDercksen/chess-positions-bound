import sys
from fractions import Fraction
def ktyp(f,r):
    x,y=min(f,7-f),min(r,7-r);a,b=min(x,y),max(x,y)
    return (0 if b==0 else 1 if b==1 else 2) if a==0 else (3 if b==1 else 4) if a==1 else 5
EL=[25,37,50,4,25,25];EH=[25,55,55,43,13,43]
def val(F,R,df,dr,z,e,f1,ua,sb=20,DK=4):
    td=ktyp(df,dr);w=1
    for f in range(8):
        for r in range(8):
            if (f,r) in((F,R),(df,dr)): continue
            d,k=abs(f-df),abs(r-dr)
            if (d==0 or k==0 or d==k) and max(d,k)<=DK: w*=EL[td]
            elif d*k==2: w*=EH[td]
    return float(Fraction(z*2**e*2**f1,w)/2**(112+7*sb+ua+14))
print(val(3,3,0,3,50610,506,int(sys.argv[1]),int(sys.argv[2])))
