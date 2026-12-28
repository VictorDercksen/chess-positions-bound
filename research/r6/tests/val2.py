from fractions import Fraction
def val2(F,R,df,dr,z,e,f1,ua,sb=20):
    w=100
    for f in range(8):
        for r in range(8):
            if (f,r) in((F,R),(df,dr)): continue
            d,k=abs(f-df),abs(r-dr)
            if max(d,k)==1: w*=64
            elif d*k==2: w*=8
    return float(Fraction(z*2**e*2**f1,w)/2**(112+7*sb+ua+14))
