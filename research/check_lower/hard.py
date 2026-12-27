import random
from replay_pred import inV0
rng=random.Random(5);sq=lambda x:'abcdefgh'.index(x[0])+8*(int(x[1])-1);dark=lambda s:(s%8+s//8)%2==0
out=[]
# (a) sampled members with the fewest free (not next to a king) men of some side that are not wrong for exchange
def score(b):
    nb=[sq(x) for x in('b1','a2','b2','b8','a7','b7')];s=0
    for f in(str.upper,str.lower):
        fr=[b[i] for i in range(64) if i not in nb and b[i]!='.' and b[i]!=f('k') and b[i]==f(b[i])]
        s=max(s,10-len(fr)+3*(not any(x in(f('q'),f('r')) for x in fr))+sum(x==f('b') for x in fr)*0.5)
    return s+0.3*sum(b[sq(x)]!='.' for x in('c1','a3','c3','c8','a6','c6','b3','c2','b6','c7','a4','a5','b4','b5'))
L=[l.split()[0] for l in open('many.txt')];L.sort(key=score,reverse=True);out+=L[:100]
# (b) constructed: white Q,R,R all next to kings, white 12 men with 3 light bishops free; and the mirrored colours
def con():
    while True:
        b=['.']*64;b[0]='K';b[56]='k'
        w=['Q','R','R','N','N','B1','B0','B0','B0'];x=rng.choice(['QN','NN','RN','RR','NQ','B1N','B1B1'])
        ex=[];i=0
        while i<len(x):
            if x[i]=='B':ex.append(x[i:i+2]);i+=2
            else:ex.append(x[i]);i+=1
        w+=ex  # 11 men
        t=['Q','R'];rng.shuffle(t);b[1],b[8]=t;b[49]='R';b[57],b[48]=rng.choice([('N','N'),('N','B'),('B','N')])
        for k in[t[0],t[1],'R']+[('B1' if y=='B' else y) for y in(b[57],b[48])]:
            if k not in w:break
            w.remove(k)
        else:
            c=rng.choice([y for y in w if y!='B0' and y!='B1'] or [None])
            if c and c not in'R':b[9]=c;w.remove(c)
            else:b[9]=rng.choice('nr')
            # black tempo needed at b8,a7 or b7 : all three are white, so replace one by a black line man
            j=rng.choice([57,48]);w.append('B1' if b[j]=='B' else b[j]);b[j]=rng.choice('qr')
            bl=['q','r','r','n','n','b1','b0']+[rng.choice(['q','r','n','b1']) for _ in range(9)]
            bl=bl[:15]
            for y in(b[9],b[j]):
                if y.islower() and y in bl:bl.remove(y)
            men=w+bl;rng.shuffle(men);men.sort(key=lambda m:m[0] not in'Bb')
            prefer=[sq(x) for x in('a4','a5','b4','b5','c1','a3','c3','c8','a6','c6','b3','c2','b6','c7')]
            ok=True
            for m in men:
                fr=[s for s in range(64) if b[s]=='.' and (len(m)==1 or dark(s)==(m[1]=='1'))]
                p=[s for s in fr if s in prefer]
                if p and rng.random()<.5:fr=p
                if not fr:ok=False;break
                b[rng.choice(fr)]=m[0]
            if ok and inV0(''.join(b)):return ''.join(b)
def mirror(b):
    return ''.join(b[8*(7-r)+f].swapcase() for r in range(8) for f in range(8))
for i in range(60):
    b=con();out.append(b if i%2 else mirror(b)); assert inV0(out[-1])
# (c) crowded west side: as many men as possible on files a-e, both windows nearly empty
random.seed(1)
W2=sorted(L,key=lambda b:sum(b[s]!='.' for s in range(64) if s%8>=5));out+=W2[:40]
# (d) 8 bishops
B8=[b for b in L if sum(x in'Bb' for x in b)==8];out+=B8[:40]
with open('hard.txt','w') as f:
    for b in out:f.write(b+' '+rng.choice('wb')+'\n')
print(len(out),out[100:102])
