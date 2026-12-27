# least share of good placements of a start window, by (white QRN, black QRN, dark w, dark b, light w, light b)
ok={}
for l in open('fam_final.txt'):
    b,t,T,G=l.split()
    if b!='37': ok[t]=(int(T),int(G))
R=range
with open('gamma.txt','w') as f:
  for wf in R(1,6):
   for bf in R(1,6):
    for dw in R(3):
     for db in R(3-dw):
      for lw in R(3):
       for lb in R(3-lw):
        if wf+bf+dw+db+lw+lb>6: continue
        g=1.0
        for i in R(wf+1):
          for j in R(bf+1):
            if i==wf and j==bf and dw+db+lw+lb==0: continue
            t=f"{wf-i}{dw}{lw}{i}{bf-j}{db}{lb}{j}"
            T,G=ok[t];g=min(g,G/T)
        f.write(' '.join(map(str,(wf,bf,dw,db,lw,lb)))+' %.17g\n'%(g*(1-1e-15)))
