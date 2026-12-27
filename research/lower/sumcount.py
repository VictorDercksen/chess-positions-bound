"""sum of count8_all.log; rounding allowance 1e-6 (REPORT 6.3); prints the integer lower bound and updates the state table"""
import re
from fractions import Fraction
d={}
for l in open('count8_all.log'):
    if l[0]=='#': continue
    p=l.split();d[int(p[0])]=p[p.index('value')+1]
# values are printed with 7 digits: subtract half a unit of the last digit, then the allowance
tot=sum(Fraction(v)-Fraction(5,10**7)*10**int(v.split('e')[1]) for v in d.values());N=int(tot*(1-Fraction(1,10**6)))
print(len(d),'configurations','%.6e'%float(tot),N)
s=open('REPORT.md').read()
s=re.sub(r'\| lower bound \*\*.*?sampled size 1\.305e40 \|','| lower bound **%d** (%.4e; %d of 54 configurations summed, count8_all.log; the rest can be added with runcount.sh and sumcount.py); sampled size 1.305e40 |'%(N,N,len(d)),s)
open('REPORT.md','w').write(s)
