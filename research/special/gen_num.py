# writes R5SpecialNum0..3.lean (kernel checks of the en passant passes) from the values for a white mover (32 numbers)
L=eval(open('/home/claude/r3/tracks/special/epvals4.txt').read().split('\n')[0]); assert len(L)==32
W=[tuple(L[4*i:4*i+4]) for i in range(8)]; B=W[::-1]
D='/home/claude/wt-r5s/ChessBound/'
n=0
for c,V in (('white',W),('black',B)):
    for h in (0,1):
        imp='ChessBound.R5SpecialSum' if n==0 else 'ChessBound.R5SpecialNum%d'%(n-1)
        o='import %s\n/-!\n# En passant passes after a move by %s, king on ranks %d to %d (kernel evaluation)\n\nThe modules `R5SpecialNum0` to `R5SpecialNum3` form an import chain, so that they are built one after\nthe other.\n-/\n\nnamespace Chess.Count\n\nset_option maxRecDepth 1000000\nset_option Elab.async false\n\n'%(imp,c,4*h+1,4*h+4)
        for r in range(4*h,4*h+4):
            for j in range(4):
                o+='theorem ep%d%s_%s : epOK .%s %d [%d] (ccOf ccT .%s)\n    %d = true := by\n  decide +kernel\n\n'%(r,'abcd'[j],c,c,r,j,c,V[r][j])
        o+='end Chess.Count\n'
        open(D+'R5SpecialNum%d.lean'%n,'w').write(o); n+=1
