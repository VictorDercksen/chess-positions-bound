# gen.py kx.txt out sb sa Mb : integer machine from the real machine (everything rounded up)
import sys,math
from fractions import Fraction as Fr
src,out,sb,sa,Mb=sys.argv[1],sys.argv[2],int(sys.argv[3]),int(sys.argv[4]),int(sys.argv[5])
LEN=[0,1,2,3,4,5,6,1,2,2]; NN=31; Pb=114
B={d:{} for d in range(8)}; A={}
for l in open(src):
    x=l.split()
    if x[0]=='T': T=Fr(float(x[1])); continue
    if x[0]=='B':
        d,j=int(x[1]),int(x[2]); r=[[] for _ in range(10)]
        for k in range(3,len(x),3): r[int(x[k])].append((int(x[k+1]),float(x[k+2])))
        B[d][j]=r
    elif x[1]=='2': A[int(x[2])]=[(int(x[k]),float(x[k+1])) for k in range(3,len(x),2)]
cnt={d:len(B[d]) for d in range(2,8)}; print(cnt,len(A))
# depth 7: values in units c(n)
mx=[0]*NN; size={7:[]}
fT=float(T)
for j in range(cnt[7]):
    s=0
    for t in range(10):
        for n,v in B[7][j][t]: s=max(s,v*fT/8.0**n/4/2**LEN[t])   # 2^112/2^114
    size[7].append(s*(1+1e-9))
val={}
for j in range(cnt[7]):
    for t in range(10):
        for n,v in B[7][j][t]: val[j,t,n]=v*fT/size[7][j]/2**LEN[t]; mx[n]=max(mx[n],val[j,t,n])
# unit of n: sigma=2^(112-3n-p)
p=[ (Mb-math.floor(math.log2(m))-1 if m>0 else 0) for m in mx]
sig=[112-3*n-p[n] for n in range(NN)]
for n in range(NN):
    if sig[n]<0: p[n]+=sig[n]; sig[n]=0
top={}; tops=[]; R={d:[] for d in range(8)}
for j in range(cnt[7]):
    row=[]
    for t in range(10):
        v=[0]*NN
        for n,_ in B[7][j][t]: v[n]=math.ceil(Fr(val[j,t,n])*Fr(2)**p[n])
        v=tuple(v)
        if not any(v): row.append([]); continue
        if v not in top: top[v]=len(tops); tops.append(v)
        row.append([(2**(LEN[t]+sb),top[v])])
    R[7].append(row)
assert all(v[n]<<sig[n] <=2**Pb for v in tops for n in range(NN))
print('top vectors',len(tops),'sigma',sig, 'max bits',max(max(v).bit_length() for v in tops))
drop=0
for d in range(6,1,-1):
    size[d]=[]
    for j in range(cnt[d]):
        s=max(sum(v*size[d+1][k] for k,v in l)/2**LEN[t]*(1/(1-(len(l)+1)/2**(LEN[t]+sb))) for t,l in enumerate(B[d][j]))
        size[d].append(s); row=[]
        for t,l in enumerate(B[d][j]):
            q=[(math.ceil(v*size[d+1][k]/s*2**sb),k) for k,v in l]
            assert sum(x for x,_ in q)<=2**(LEN[t]+sb),(d,j,t)
            row.append(q)
        R[d].append(row)
    print('depth',d,'sizes',min(size[d]),max(size[d]),'terms/function',sum(len(l) for r in R[d] for l in r[:7])/cnt[d],
      'coef 1:',sum(x==1 for r in R[d] for l in r for x,_ in l)/sum(1 for r in R[d] for l in r for x in l))
# states at depth 2: a = ceil(a size 2^sa)
rho=max(sum(v*size[2][j] for j,v in A[i]) for i in A)
rho=2**math.ceil(math.log2(rho*(1+2**-10))); ua=sa-round(math.log2(rho)); assert ua>=0
As=[[(math.ceil(v*size[2][j]/rho*2**sa),j) for j,v in A[i]] for i in range(len(A))]
json=None
def wr(f,l): f.write(' '.join(map(str,l))+'\n')
with open(out,'w') as f:
    wr(f,[sb,sa,Mb,ua]); wr(f,sig); wr(f,[len(tops)])
    for v in tops: wr(f,v)
    for d in range(7,1,-1):
        wr(f,[cnt[d]])
        for r in R[d]:
            for l in r: wr(f,[len(l)]+[z for y in l for z in y])
    wr(f,[len(As)])
    for l in As: wr(f,[len(l)]+[z for y in l for z in y])
print('rho',rho,'A terms',sum(map(len,As))/len(As),'max sum',max(sum(x for x,_ in l) for l in As)/2**sa)
