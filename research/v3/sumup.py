from fractions import Fraction
S=0.0;Gr=0.0;n=0;seen=set();C={}
for l in open('count3.txt'):
    w=l.split()
    if w and w[-1]=='E' and (w[0],w[1]) not in seen: seen.add((w[0],w[1]));v=float(w[-2]);S+=v;n+=1;C[w[0]]=C.get(w[0],0)+v;Gr+=float(w[w.index('gross')+1])
E=0.0;t=0
for l in open('order.txt'): E+=float(l.split()[2]);t+=1
D=sum(float(l.split()[2]) for l in open('order.txt') if tuple(l.split()[:2]) in seen)
print('triples %d of %d, sum %.6e, gross %.3e, times 8 = %.5e; sampled weight of the counted ones %.4e, of all %.4e (times 8)'%(n,t,S,Gr,8*S,8*D,8*E),C)
