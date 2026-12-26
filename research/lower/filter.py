"""keep only configurations whose class of king pairs is good (graph.py) and where no neighbour square of one king is at knight's distance of the other king"""
import re,subprocess
t=subprocess.run(['python3','graph.py'],capture_output=True,text=True).stdout
bad=set(re.findall(r"\('([a-h]\d[a-h]\d)'",[l for l in t.split('\n') if l.startswith('bad classes')][0]))
nm=lambda s:'abcdefgh'[s%8]+str(s//8+1)
nb=lambda s:{y*8+x for x in range(8) for y in range(8) if max(abs(x-s%8),abs(y-s//8))==1};kn=lambda s:{y*8+x for x in range(8) for y in range(8) if sorted((abs(x-s%8),abs(y-s//8)))==[1,2]}
out=[];n=0;drop=set()
for c in open('classD.txt').read().split('CLASS ')[1:]:
    a,b=map(int,c.split()[:2]);rows=c.split('\n');T=[int(x.split()[1]) for x in rows if x.startswith('T ')]
    if len(T)<2 or len([x for x in rows[1:] if x and x[0].isdigit()])!=sum(T): print('incomplete',nm(a)+nm(b));continue
    if nm(a)+nm(b) in bad or nb(a)&kn(b) or nb(b)&kn(a): drop.add(nm(a)+nm(b));continue
    out.append('CLASS '+c);n+=1
open('classD_final.txt','w').write(''.join(out));print('kept',n,'configurations; dropped classes',sorted(drop))
