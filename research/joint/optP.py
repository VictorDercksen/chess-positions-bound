# joint optimisation of the two weight points of each side: optP.py samp ring
exec(open('optK.py').read().split("no=(1.")[0])
no=(1.,.548,.534,.751)
def gD(p):
    try: return (tot(A,Dside([T(p[:3]),T(p[3:])])[0])/ex).mean()
    except Exception: return 9
def gM(p):
    try: return (tot(Mside([T(p[:3]),T(p[3:])],None,range(4),[term(*no)])[0],B)/ex).mean()
    except Exception: return 9
T=lambda p:term(1.,*np.exp(p))
SD=[(.5333,.5269,.7657,.4004,.4161,.6868),(.6,.6,.85,.42,.42,.70)];SM=[(.5026,.5022,.7634,.4402,.4596,.7907)]
for name,F,sts in (('D',gD,SD),('M',gM,SM))[int(sys.argv[3]):int(sys.argv[4])]:
    for s in sts:
        p,v=nm(F,np.log(s),.12,110); print(name,np.exp(p).round(4),'loss %.4f'%v,'t=%.0f'%(time.time()-t0),flush=True)
