import numpy as np
L=[l.split() for l in open('../joint/blind.txt')]; w=[.75,.875,.90625,.953125,.875]; d={}
for x in L:
    k=tuple(int(y) for y in x[1:5]); pc=int(x[5]); f=[int(y) for y in x[6:12]]; N=float(x[12]); W=w[4]**pc*w[0]**(f[0]+f[1])*w[1]**f[2]*w[2]**(f[3]+f[4])*w[3]**f[5]
    z=d.setdefault(k,[(0,),(0,)]); z[x[0]=='X']=max(z[x[0]=='X'],(N/W,pc,f))
c={tuple(int(y) for y in l.split()[:4]):l.split() for l in open('c1.txt')}
for k in list(d)[:12]: print(k,'S %.4e X %.4e'%(d[k][0][0],d[k][1][0]),d[k][0][1:],d[k][1][1:],'table %.4e %.4e'%(float(c[k][4]),float(c[k][5])),'ratio %.4f'%(max(float(c[k][4]),float(c[k][5]))/max(d[k][0][0],d[k][1][0])))
