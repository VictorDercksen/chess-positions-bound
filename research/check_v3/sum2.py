import math
from math import comb
V=comb(61,25)*8**25
def rd(fn):
    s=v=var=ng=0;n=0
    for l in open(fn):
        t=l.split()
        if len(t)<6:continue
        N,m,g=map(int,t[3:]);s+=m/N*V;v+=float(t[2]);var+=m/N/N*V*V;ng+=g/N*V;n+=1
    return n,s,math.sqrt(var),v,ng
n,s,e,v,g=rd('mcoc.txt');print('counted triples %d: formula*8 %.4e, own*8 %.4e +- %.1e, ratio %.4f'%(n,8*v,8*s,8*e,v/s))
n,s,e,v,g=rd('all.txt');print('all triples %d: own*8 %.4e +- %.1e, without good placement %.4e'%(n,8*s,8*e,8*(s+g)))
r=[]
for l in open('mcoc.txt'):
    t=l.split();N,m=int(t[3]),int(t[4])
    if m>=100:r.append(float(t[2])/(m/N*V))
print('single triples with at least 100 hits',len(r),'ratio min %.3f max %.3f'%(min(r),max(r)))
