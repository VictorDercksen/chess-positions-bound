import sys,numpy as np
sys.argv=['pred2.py','samp_K1.txt','1','1','1','.5138,.5111,.7525','.5026,.5022,.7634']
exec(open('pred2.py').read())
q=np.loadtxt('mcf.txt'); print(q.shape,len(r)); R2=q[:,0]/q[:,1]; print('exact count equal:',np.mean(np.abs(q[:,1]/ex-1)<1e-9),' mean loss mc',(ww*R2).sum()/ww.sum(),' lp4',(ww*r).sum()/ww.sum(),' equal',np.mean(np.abs(R2/r-1)<1e-6))
bad=np.nonzero(np.abs(R2/r-1)>1e-6)[0][:8]
for i in bad: print(I[i],q[i],ex[i],r[i],R2[i])
for nm,s in (('E small cap',cap-0),('mM',mM),('mD',mD)): print(nm,[(int(v),round(float((R2[s==v]/r[s==v]).mean()),3),int((s==v).sum())) for v in np.unique(s)])
