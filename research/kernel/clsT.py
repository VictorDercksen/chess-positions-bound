import sys,collections
def cls(fen):
    b=fen.split()[0].split('/'); g=[]
    for r in b:
        s=''
        for ch in r: s+= '.'*int(ch) if ch.isdigit() else ch
        g.append(s)
    g=g[::-1]
    files=[''.join(g[y][x] for y in range(8) if g[y][x] in 'Pp') for x in range(8)]
    n=collections.Counter()
    for y in range(8):
        for x in range(8):
            ch=g[y][x]
            if ch=='.' or ch in 'Pp': continue
            if ch in 'Bb': ch+= 'd' if (x+y)%2==0 else 'l'
            n[ch]+=1
    return files,n
def stat(files,n):
    r={}
    for w in (1,0):
        g=lambda k:n[(k[0].upper() if w else k[0])+k[1:]]
        init={'q':1,'r':2,'n':2,'bd':1,'bl':1}
        p=sum(f.count('P' if w else 'p') for f in files)
        e=sum(max(g(k)-v,0) for k,v in init.items()); d=sum(max(v-g(k),0) for k,v in init.items())
        r[w]=(p,e,d,8-p-e)
    f=0
    for s in files:
        w=0
        for c in s:
            if c=='P': w+=1
            elif w: w-=1; f+=1
    return r,f
if __name__=='__main__':
    lab=sys.argv[1]; k=0
    for l in open('survT.txt'):
        a=l.split(' ',2)
        if a[1]!=lab: continue
        fs,n=cls(a[2]); r,f=stat(fs,n)
        (p,e,d,m),(P,E,D,M)=r[1],r[0]
        print('|'.join(x or '-' for x in fs).ljust(30),'W p%d e%d d%d m%d  B p%d e%d d%d m%d f%d slack%d'%(p,e,d,m,P,E,D,M,f,f+d+D+2*(m+M)-8),dict(n))
        k+=1
        if k>=int(sys.argv[2]): break
