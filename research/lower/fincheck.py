import pickle
for x in range(5):
    _,ops,b,T=pickle.load(open('sched%d.pkl'%x,'rb'))
    best=[]
    for W,H in ((3,4),(4,3)):
        for x0 in range(9-W):
            for y0 in range(9-H):
                S=[(y0+j)*8+x0+i for i in range(W) for j in range(H)]
                if any(s%8<3 or s in (6,7,62,63) for s in S): continue
                m=[s for s in S if s in b];d=sum(1 for s in m if b[s][1] in 'WB' and (s%8+s//8)%2==0);l=sum(1 for s in m if b[s][1] in 'WB' and (s%8+s//8)%2)
                if len(m)<=5 and d<=3 and l<=3: best.append((len(m),W,x0,y0))
    print(x,'men',len(b),'white',sum(1 for m in b.values() if m[0]==0),'tempo',T,[ ''.join(b[s][1] if b[s][0]==0 else b[s][1].lower() for s in (0,1,8,9)),''.join(b[s][1] if b[s][0]==0 else b[s][1].lower() for s in (56,57,48,49))],'start windows',len(best))
