# order.py : all targets in the order of the runs: certificates, S1, castling, S2 (fallback), assembly
import glob,os
O='/home/claude/wt-r6/ChessBound/'
n=lambda p: sorted(os.path.basename(x)[:-5] for x in glob.glob(O+p))
print(' '.join(['R7CItAll','R7Ca11']+[f'R7C{X}All' for X in ('Et','It','E','I','Es')]+n('R7S[0-9]*.lean')+n('R7Ca[0-9]*.lean')+n('R7P[0-9]*.lean')+['R7Cas','R7Count','R7Cert']))
