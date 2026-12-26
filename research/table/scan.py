from opt import *
import itertools
r=[]
for l,k,ad,k2,p in itertools.product([3/4,49/64],[7/8,55/64],[7/8,29/32,57/64,115/128],[15/16,61/64,121/128],[7/8,55/64,27/32,53/64]): r.append((loss(np.log(ex([l,k,ad,k2,p]))),l,k,ad,k2,p))
r.sort(); [print('%.5f'%x[0],x[1:]) for x in r[:14]]
print([ (x[0],x[1:]) for x in r if x[1:]==(.75,.875,.875,.9375,.875)])
