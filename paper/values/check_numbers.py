"""Check the numbers and Lean names in paper.tex against their sources in this repository.

What this does not cover: results of sampling, running times, the split of the 5669 trees and the
numbers taken from the literature. Their sources are research/solve/REPORT.md and the papers cited.
"""
import glob, os, re, sys
here = os.path.dirname(os.path.abspath(__file__)); root = os.path.join(here, '..', '..')
read = lambda *p: open(os.path.join(root, *p), encoding='utf-8').read()
tex = read('paper', 'values', 'paper.tex')
bad = []
def say(name, good, note='WRONG'):
    if not good: bad.append(name)
    print(f'{name:32}', 'ok' if good else note)
num = lambda s: int(s.replace('\\,', ''))
mac = lambda n: re.search(r'\\newcommand\{\\%s\}\{(.*?)\}\s*(%%.*)?$' % n, tex, re.M).group(1)
report, mini = read('research', 'solve', 'REPORT.md'), read('research', 'solve', 'mini', 'README.md')

# the counted set: the five rows, weighted by the number of images
rows = re.findall(r'^a1, h1 .*|^a1, h8 .*|^a1, g1 .*', tex, re.M)
cells = [[c.strip(' \\') for c in r.split('&')] for r in rows]
say('sum of the five counts', len(cells) == 5 and sum(int(c[2]) * int(c[3]) for c in cells) == num(mac('nwin')))
for c in cells: say('count ' + c[2][:12] + '...', c[2] in report)
say('total in the report', mac('nwin') in report)

# the random sample
say('positions with a winner', f"{mac('nProved')} of {num(mac('nSample'))}" in report)
bars = [int(b.split('/')[1]) for b in mac('bars').split(',')]
say('bars add up', sum(bars) == num(mac('nProved')))
say('share', f"{100 * num(mac('nProved')) / num(mac('nSample')):.1f}\\%" == mac('shareSample'))

# the 5x5 branches
block = tex[tex.index('\\newcommand{\\branchrows}'):tex.index('% ---- end of the 5x5 block')]
branches = re.findall(r'^(1\..*?)\s*& (White|Black) & ([\d\\,]+) & ([\d\\,]+) & (yes|no)', block, re.M)
for name, side, n, r, s in branches:
    line = re.search(rf'^\| After {re.escape(name)} {side} never loses .*', mini, re.M)
    line = line.group(0) if line else ''
    say(f'5x5 {name}', all(re.search(rf'\b{num(x)}\b', line) for x in (n, r)) and (s == 'yes') == ('pyffish' in line))
words = 'zero one two three four five six seven eight nine ten eleven twelve thirteen fourteen'.split()
sides = [b[1] for b in branches]
for m, k in (('nBranches', len(branches)), ('nWhiteDone', sides.count('White')), ('nBlackDone', sides.count('Black')),
             ('nWhiteOpen', 7 - sides.count('White')), ('nBlackOpen', 7 - sides.count('Black'))):
    say(m, mac(m) == words[k])

# the library of boxes
say('11716 boxes', '11\\,716' in tex and '11716 boxes' in report and 3000 + 8716 == 11716 == 2836 + 8880)

# Lean names
src = ''.join(open(f, encoding='utf-8').read() for d in ('ChessBound', 'ChessSolve') for f in
              glob.glob(os.path.join(root, d, '*.lean')) + glob.glob(os.path.join(root, d, 'Library', '*.lean')))
table = tex[tex.index('This paper & Lean'):tex.index('\\caption{Statements in this paper')]
for name in re.findall(r'\\lean\{([^}]*)\}', table):
    n = name.replace('\\_', '_').split('.')[-1]
    say(name.replace('\\_', '_'), re.search(rf'^(theorem|def|structure|inductive) (?:\w+\.)*{n}\b', src, re.M), 'MISSING')
say('lines of Rules.lean', f"{len(read('ChessBound', 'Rules.lean').splitlines())} lines of \\lean{{Rules.lean}}" in tex)
sys.exit(f'not ok: {bad}' if bad else 0)
