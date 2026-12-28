# coverage: home pawn, x = white captures, promoted bishops per side and colour (at most 4 bishops of a colour in all: at most 2 promoted per colour)
have={};W={}
for l in open('ck3.txt'):
    t=l.split()
    if t[1]!='OK':continue
    k=(t[2],int(t[3]));x=int(t[4]);P=tuple(map(int,t[5:9]));have.setdefault((k,x),set()).add(P) # white dark, white light, black dark, black light
    have.setdefault((('B' if k[0]=='W' else 'W',k[1]),4-x),set()).add((P[3],P[2],P[1],P[0]))
n=0;miss=[]
for c in 'WB':
  for f in range(8):
    for x in range(5):
      pw=16-(4-x)-8-(c=='W');pb=16-x-8-(c=='B')
      for a in range(3):
        for b in range(3):
          for d in range(3-a):
            for e in range(3-b):
              if a+b>pw or d+e>pb:continue
              n+=1
              if not any(all(q>=r for q,r in zip(P,(a,b,d,e))) for P in have.get(((c,f),x),())):miss.append((c,f,x,a,b,d,e))
print(n,len(miss),miss)
