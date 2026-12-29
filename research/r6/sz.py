import sys,math
LEN=[0,1,2,3,4,5,6,1,2,2]; NN=31
B={d:{} for d in range(9)}; D0=3
A={d:{} for d in range(9)}
for l in open(sys.argv[1]):
    x=l.split()
    if x[0]=='T': T=float(x[1]); continue
    if x[0]=='B':
        d,j=int(x[1]),int(x[2]); r=[[] for _ in range(10)]
        for k in range(3,len(x),3): r[int(x[k])].append((int(x[k+1]),float(x[k+2])))
        B[d][j]=r
    else: A[int(x[1])][int(x[2])]=[(int(x[k]),float(x[k+1])) for k in range(3,len(x),2)]
S={8:[[T/8.0**n if m==n else 0 for n in range(NN)] for m in range(NN)]}
for d in range(7,1,-1):
    if not B[d]: break
    S[d]=[]
    for j in range(len(B[d])):
        S[d].append([max(sum(v*S[d+1][k][n] for k,v in l)/2**LEN[t] for t,l in enumerate(B[d][j])) for n in range(NN)])
    print('depth',d)
    f=lambda v:' '.join('%4.0f'%(math.log2(x) if x else -99) for x in v)
    big=sorted(range(len(S[d])),key=lambda j:-max(S[d][j]))
    for j in big[:3]+big[len(big)//2:len(big)//2+1]+big[-1:]: print('%4d'%j,f(S[d][j]))
    # coefficients that make it big: distribution of max over n of term ratio
