#!/usr/bin/env python3
"""roots.py DEPS OUT MODULE.. : open theorems of the modules, one per line"""
import sys; from need import proved
P=proved(); M={'ChessBound.'+m for m in sys.argv[3:]}
r=[n for l in open(sys.argv[1]) for m,n in [l.rstrip('\n').split('\t')[:2]] if m in M and n not in P]
open(sys.argv[2],'w').write(''.join(x+'\n' for x in r)); print(len(r))
