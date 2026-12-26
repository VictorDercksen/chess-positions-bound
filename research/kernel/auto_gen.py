# Deterministic automaton for min(K1, cap+1), layer by layer, minimised, with witness vectors.
import lean_gen as g
rep=[ [[row[6*l+r] for r in range(6)] for l in range(6)] for row in g.rep]
A=[[[99 if a[l][r]==3 else a[l][r]+g.cost[r] for r in range(6)] for l in range(6)] for a in rep]
NC=len(A)
def build(cap):
    INF=99
    S=[[(0,)+(INF,)*5]];D=[]
    for d in range(8):
        idx={};row=[]
        for v in S[d]:
            t=[]
            for a in A:
                u=[min(v[l]+a[l][r] for l in range(6)) for r in range(6)]
                u=tuple(x if x<=cap else INF for x in u)
                if d==7: u=(u[0],)
                t.append(idx.setdefault(u,len(idx)))
            row.append(t)
        D.append(row);S.append(list(idx))
    out=[min(v[0],cap+1) for v in S[8]]
    m=[None]*9; m[8]=out[:]; N=[None]*8; size=[0]*9; size[8]=cap+2
    for d in range(7,-1,-1):
        idx={};m[d]=[]
        for t in D[d]: m[d].append(idx.setdefault(tuple(m[d+1][x] for x in t),len(idx)))
        N[d]=[list(k) for k in idx]; size[d]=len(idx)
    V=[None]*9; V[8]=[[s]+[0]*5 for s in range(cap+2)]
    for d in range(7,-1,-1):
        V[d]=[[max(0,max(V[d+1][N[d][s][k]][r]-A[k][l][r] for k in range(NC) for r in range(6))) for l in range(6)] for s in range(size[d])]
    assert V[0][0][0]==0
    for d in range(8):
        for s in range(size[d]):
            for k in range(NC):
                for l in range(6):
                    for r in range(6): assert V[d+1][N[d][s][k]][r]<=V[d][s][l]+A[k][l][r]
    return S,D,m,N,size,V,out
if __name__=='__main__':
    o=[]
    for cap in (4,5):
        S,D,m,N,size,V,out=build(cap); print(cap,size,[len(x) for x in S],max(max(max(v) for v in x) for x in V))
        t=[sum(N[d][s][k]<<(6*(16*s+k)) for s in range(size[d]) for k in range(NC)) for d in range(8)]
        w=[sum(V[d][s][e]<<(3*(8*s+e)) for s in range(size[d]) for e in range(6)) for d in range(9)]
        o.append(f"def kA{cap} : KAut where\n  cap := {cap}\n  size := {size}\n  next := [\n    "+",\n    ".join(map(hex,t))+"]\n  wit := [\n    "+",\n    ".join(map(hex,w))+"]\n")
    open('/tmp/auto.txt','w').write("\n".join(o))
