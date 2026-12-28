# cross-check of a certificate with pyffish (rules of variant "gardner"): python3 ffcheck.py set.txt w|b [sample]
import sys,random,pyffish as f
fn,S=sys.argv[1:3];k=int(sys.argv[3]) if len(sys.argv)>3 else 5000
def mir(b):return '/'.join(r[::-1] for r in b.split('/'))
L=[l.split() for l in open(fn)];P={l[0] for l in L}
sq=lambda s:'abcde'[s%5]+str(s//5+1)
men=lambda b:sum(c.isalpha() for c in b)
bare=lambda b:sum(c.isalpha() and (c.isupper()!=(S=='w')) for c in b)==1
random.seed(1);n=rep=tab=nt=0
for l in random.sample(L,min(k,len(L))):
    b,t,a,d,p=l[0],l[1],*map(int,l[2:]);assert t==S
    F=f'{b} {t} - - 0 1';lm=f.legal_moves('gardner',F,[])
    if a<0:assert not lm and not f.gives_check('gardner',F,[]);n+=1;continue
    m=sq(a)+sq(d)+(' nbrq'[p] if p else '');assert m in lm,(F,m,lm)
    G=f.get_fen('gardner',F,[m]);n+=1;g=G.split()[0]
    if men(g)<=5 or bare(g):nt+=1;continue
    for r in f.legal_moves('gardner',G,[]):
        q=f.get_fen('gardner',G,[r]).split()[0];rep+=1
        if men(q)<=5 or bare(q):tab+=1
        else:assert q in P or mir(q) in P,(F,m,r,q)
print(f'{n} positions agree; {nt} moves straight into the tables; {rep} replies, {tab} into the tables, the rest in the set')
