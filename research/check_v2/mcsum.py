import math,collections
au=dict(a1e1=5.141e39,a1f1=5.858e39,a1g1=8.237e39,a1h1=5.852e39,a1h2=9.437e39,a1h3=6.234e39,a1h4=2.101e39,b1f1=4.096e39,b1g1=2.904e39,b1h2=7.094e39,b1h3=4.419e39,b1h4=1.524e39,b1b8=2.632e39,b1c8=3.432e39,c1h3=3.341e39,c1c8=5.123e38,a1h8=1.646e39,d1h5=1.045e38)
H=collections.defaultdict(lambda:[0,0,0,0])
U=1
for i in range(26):U=U*(62-i)//(i+1)
U*=8**26*2 # both sides to move
for l in open('mc.txt'):
    t=l.split();h=H[t[2]];h[0]+=float(t[4]);h[1]=int(t[6]);h[2]+=int(t[8]);h[3]+=int(t[10])
T=V=0;C=0
for k,(d,o,m,c) in H.items():
    x=U*o*m/d;e=x/math.sqrt(m);T+=x;V+=e*e;C+=U*o*(m+c)/d
    print(k,'members %d  size %.4e +- %.1e  author bound %.3e ratio %.3f  margin %.0f sigma'%(m,x,e,au[k],au[k]/x,(x-au[k])/e))
print('sum %.5e +- %.1e ; without "good" %.4e ; author sum %.5e'%(T,math.sqrt(V),C,sum(au.values())))
