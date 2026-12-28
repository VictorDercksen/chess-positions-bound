import pickle,sys
sys.path.insert(0,'/home/claude/r3/tracks/r6')
cnt,rows,st8=pickle.load(open('/home/claude/r3/tracks/r6/mach.pkl','rb'))
for t in sys.argv[1:]:
    c={tuple(map(int,l.split()[1:5])):int(l.split()[5]) for l in open(t+'.tgt')}
    with open(t+'.g8','w') as h:
        for R in st8:
            G=[0]*31; s=0
            for k in R: k=tuple(k); s=k[1]+k[2]; G[k[0]]=c.get(k,0)
            h.write(str(s)+' '+' '.join(map(str,G))+'\n')
