# total bound = plain(C) + castling(C) + en passant(L1) + both(L1). One weight term per side.
import sys; sys.argv=['x']
exec(open('final.py').read().split("if __name__")[0])
wD=(.5333,.5269,.7657);wM=(.5419,.5301,.7615)
tb=lambda n:'wtab2.bin' if n==0 else 'wtab2_r%d.bin'%n
pc=lambda x:bin(x).count('1')
def castle(tag,ring): return 2*sum(bound(tag,wD,wM,ring,[u],tb(pc(u//4)),tb(pc(u%4))).sum() for u in range(1,16))
def have(tag,n): return len(glob.glob('out/%s.*.bin'%tag))>=n
r={}
if have('L1a',32): r['plain L1']=4*bound('L1a',wD,wM,True).sum()
if have('C7a',32): x=4*bound('C7a',wD,wM,False); r['plain C']=x.sum(); print('plain C by status (none,P,O,G,N,NO,NG,OG3,OG4,OO,GG):',' '.join('%.3e'%y for y in x)); r[' of which double checks']=x[5:].sum()
if have('L1ep',32): r['ep L1']=4*bound('L1ep',wD,wM,True).sum()
if have('L1cas',15): r['castling L1']=castle('L1cas',True)
if have('C7cas',15): r['castling C']=castle('C7cas',False)
if have('L1ce',15): r['castling and ep L1']=castle('L1ce',True)
for k,v in r.items(): print('%-26s %.5e'%(k,v))
g=lambda *k:sum(r[x] for x in k) if all(x in r for x in k) else float('nan')
print('TOTAL L1 %.5e'%g('plain L1','ep L1','castling L1','castling and ep L1')); print('TOTAL C  %.5e'%g('plain C','ep L1','castling C','castling and ep L1'))
