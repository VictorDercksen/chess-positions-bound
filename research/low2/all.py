# Names, frames and captures of all families: king pair (A..H), number of white men 12..16
import itertools,json,sys
def caps(fr,x):
    """captures: x by White, 4-x by Black, one in each pair of files"""
    pr=[(0,1),(2,3),(4,5),(6,7)]
    # pairs near the kings get white or black captures first, the file next to the corner is left by the capturing pawn
    out=[]
    for k,s in enumerate(itertools.product((0,1),repeat=4)):
        if s.count(0)!=x: continue
        for d in itertools.product((0,1),repeat=4):
            out.append([(c,p[e],p[1-e]) for c,p,e in zip(s,pr,d)])
    return out
if __name__=='__main__':
    sys.path.insert(0,'/home/claude/wt-low2/research/low2')
    from design import design
    for fr in 'ABCDEFGH':
        for x in range(5):
            best={}
            for cp in caps(fr,x):
                c=design(fr,cp,0)
                if c is None: continue
                e=c['early']; k=(sum(1 for a,_ in e if a==0),sum(1 for a,_ in e if a==1))
                # colours of the new men: dark and light squares for each side
                y=[(a,(z//8+z%8)%2==0) for a,_,_,z,*_ in c['pros']]
                cc=tuple(min(2,y.count((a,d))) for a in (0,1) for d in (True,False))
                best.setdefault((k,cc),cp)
            print(fr,'white men',12+x,sorted(((sum(k),k,cc),cp) for (k,cc),cp in best.items())[:3])
