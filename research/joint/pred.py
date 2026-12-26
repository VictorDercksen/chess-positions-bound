# sample prediction: size of the sample set times mean loss. pred.py samp ring nD nM w...
exec(open('optK.py').read().split("no=(1.")[0])
nD,nM=int(sys.argv[3]),int(sys.argv[4]); W_=[tuple(map(float,x.split(','))) for x in sys.argv[5:]]; tD=[term(1.,*w) for w in W_[:nD]]; tM=[term(1.,*w) for w in W_[nD:]]
b,CDs=Dside(tD); a,_=Mside(tM,None,range(4),[term(1.,.548,.534,.751)])
r=tot(a,b)/ex; print('loss M %.4f D %.4f both %.4f +- %.4f'%((tot(a,B)/ex).mean(),(tot(A,b)/ex).mean(),r.mean(),1.96*r.std()/len(r)**.5))
