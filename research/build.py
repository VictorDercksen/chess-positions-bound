"""Benchmark: Tromp's 2 x 10^6 uniform samples of urpositions with legality labels.
Row: weight(1/multiplicity) label FEN(4 fields). label: L legal, or reason of illegality.
The first million (seed A) is for development, the second is held out where available."""
import re,collections
R='/home/claude/ref/ChessPositionRanking/'
def fenkey(l): return ' '.join(l.split()[:4])
lab={}
for l in open(R+'Texel.out.94903'):
    m=re.search(r' (legal|illegal): ?(.*)',l)
    r='L' if m.group(1)=='legal' else m.group(2).strip()
    r='L' if r.startswith('proof') and m.group(1)=='legal' else r
    k='kernel' if 'kernel' in r else 'lastmove' if 'last move' in r else 'lossy' if 'Lossy' in r else r if r=='L' else 'other'
    lab[fenkey(l)]=k
c=collections.Counter();w=collections.Counter();miss=0
out=open('dev.txt','w')
for l in open(R+'sortedRnd1mFENs'):
    f=l.split(); k=fenkey(l); wt=1/int(f[5]); la=lab.get(k,'basic')
    c[la]+=1; w[la]+=wt; out.write(f'{wt:.6f} {la} {k}\n')
print(c); T=8726713169886222032347729969256422370854716254
for k in w: print(k, '%.4e'%(w[k]/1e6*T))
