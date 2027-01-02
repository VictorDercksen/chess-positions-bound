"""Check 1000 random strategy trees of the sample with the rules of python-chess.
usage: python3 python_chess_check.py sample10000.txt   (unpacked). Repository: environment variable CPB."""
import sys, os, random, re, chess
R = os.environ.get('CPB', '/home/claude/chess-positions-bound')
exec(open(R + '/research/solve/verify.py').read().split('ok=bad=0')[0])     # toks, parse, check
L = [l.rstrip('\n').split('\t') for l in open(sys.argv[1])]
random.seed(1); S = random.sample([l for l in L if l[1] != '?'], 1000); ok = 0
for f, r, _, c in S:
    b = chess.Board(f + ' 0 1'); t, _ = parse(toks(c), 0)
    ok += check(b, t) and (t != '#' and t[0] == 'm') == (r == 'W')
print('python-chess:', ok, 'of', len(S), 'trees confirmed,', cnt, 'nodes')
