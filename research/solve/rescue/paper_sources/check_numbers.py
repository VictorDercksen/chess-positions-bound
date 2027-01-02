"""Check the numbers and Lean names in paper.tex against their sources.

usage: python3 check_numbers.py
CPB   = checkout of chess-positions-bound, branch solve (default /home/claude/chess-positions-bound)
SOLVE = working directory of the runs (default /home/claude/solve); checks that need it are SKIPPED if it is missing

ok       recomputed or read from a primary file (Lean source, data file, program output)
ok (doc) agrees with a statement in the repository notes, for which no primary file was available
LIST     not traced by this script; the source is given
Every number in the text must be claimed by one of these checks, otherwise it is reported as UNCLAIMED.
"""
import re, os, glob, gzip, math, subprocess, sys
here = os.path.dirname(os.path.abspath(__file__))
R = os.environ.get('CPB', '/home/claude/chess-positions-bound')
W = os.environ.get('SOLVE', '/home/claude/solve')
rd = lambda *p: open(os.path.join(*p)).read()
tex = rd(here, 'paper.tex'); flat = re.sub(r'\s+', ' ', tex)
rep, mini, plan = rd(R, 'research/solve/REPORT.md'), rd(R, 'research/solve/mini/README.md'), rd(R, 'research/solve/PLAN.md')
claimed, bad = set(), 0

def show(tag, what, note=''):
    global bad
    bad += tag == 'WRONG'
    print(f'{tag:9}{what}' + (f'   [{note}]' if note else ''))
def claim(s):
    claimed.update(re.findall(r'\d+(?:\.\d+)?', s.replace('\\,', '')))
def check(what, cond, *texts, doc=False):
    """cond: the source agrees. texts: strings that must occur in the paper; their numbers count as claimed."""
    miss = [t for t in texts if t not in flat]
    for t in texts: claim(t)
    show('WRONG' if miss or not cond else 'ok (doc)' if doc else 'ok', what, f'not in paper: {miss}' if miss else '')
def listed(what, source, *texts):
    miss = [t for t in texts if t not in flat]
    for t in texts: claim(t)
    show('WRONG' if miss else 'LIST', what, f'not in paper: {miss}' if miss else source)
def group(n): return re.sub(r'(?<=\d)(?=(\d{3})+$)', r'\\,', str(n))

# ---- 1. the counted set
rows = re.findall(r'^a1, (\w\d) & (\w\d) & (\d+) & (\d+) & ([\d.]+) & (\d+)\\\\', tex, re.M)
N = int(re.search(r'\\newcommand{\\nwin}{(\d+)}', tex).group(1))
check('count: sum over the table with images', sum(int(r[2]) * int(r[3]) for r in rows) == N and len(rows) == 5, *[r[2] for r in rows])
claim(' '.join(' '.join(r[3:]) for r in rows)); claim(str(N))
check('count: rounded', f'{N/1e36:.1f}' == '7.8', '7.8\\times10^{36}')
q = rd(here, 'data/queen_out.txt'); g = lambda n: int(re.search(rf'^{re.escape(n)} (\d+)$', q, re.M).group(1))
runs = [g('c12.0') + g('c12.0.rest') + g('r12.0'), g('c12.1') + g('r12.1')] + [int(x) for x in re.findall(r'^config \d+ loser \d: (\d+)', q, re.M)]
check('count: table equals the program output (data/queen_out.txt)', runs == [int(r[2]) for r in rows])
V1 = 1.3086e40; assert '1.3086e40' in rd(R, 'research/check_v1/REPORT.md')
exp = [2 * 520000 * int(r[2]) * int(r[3]) / V1 for r in rows]
check('count: expected numbers, 520000 placements, either side to move, |V1| = 1.3086e40',
      all(f'{e:.1f}' == r[4] for e, r in zip(exp, rows)), '520\\,000 random placements', '1.309\\times10^{40}')
check('count: totals of expected and found', f'{sum(exp):.0f}' == '618' and sum(int(r[5]) for r in rows) == 637, '637 in total against 618')
if os.path.isdir(W + '/v1'):
    n = lambda f: sum(1 for _ in open(f'{W}/v1/{f}'))
    check('count: sample size and accepted positions (v1/*.txt)', n('all.txt') == 520000 and [n(f'h{x}.txt') for x in (120, 121, 390, 391, 80)] == [int(r[5]) for r in rows])
else: show('SKIPPED', 'count: sample files')
check('count: share of 4.82e44', f'{N/4.82e44:.1e}' == '1.6e-08', '1.6\\times10^{-8}')
check('the set V1: 28 men, no pawns, edge, distance >= 4', '28 men, no pawns' in rd(R, 'research/lower/REPORT.md') and 'both kings on the edge at distance >= 4' in rd(R, 'research/lower/REPORT.md'), '28 men', doc=True)
a, b = 1218414680037683203311608533020807, 1490360281919209666846206936016838
check('knight mates: 5.4e33', str(a) in rep and str(b) in rep and f'{2*(a+b)/1e33:.1f}' == '5.4', '5.4\\times10^{33}', doc=True)
check('a mate in 45% of 20000 members of V1', '45% have a forced mate' in rep and '(20000 positions)' in rep, '45\\% of 20\\,000 random positions', doc=True)

# ---- 2. Lean sources
lean = {f: rd(f) for f in glob.glob(R + '/ChessSolve/**/*.lean', recursive=True)}
src = ''.join(lean.values()) + rd(R, 'ChessBound/Rules.lean')
decl = lambda n: re.search(rf'^(?:theorem|def|structure|inductive) (?:\w+\.)*{re.escape(n)}\b', src, re.M)
table = tex[tex.index('This paper & Lean'):tex.index('\\caption{Statements')]
names = [x.replace('\\_', '_') for x in re.findall(r'\\lean\{([^}]*)\}', table + tex[tex.index('A reader who wants'):tex.index('The proofs depend')])]
miss = [n for n in names if n != 'Rules.lean' and not decl(n[4:] if n.startswith('Box.') else n)]
check(f'Lean names declared ({len(names)}): {miss or "all"}', not miss)
st2 = re.search(r'theorem solve_sound.*?Wins c\.opp p', src, re.S).group()
check('statement of solve_sound as printed', re.sub(r'\s+', ' ', st2) in flat)
stmt = re.search(r'theorem box_sound.*?Wins c p', src, re.S).group()
check('statement of box_sound as printed', re.sub(r'\s+', ' ', stmt) in flat)
lib = re.findall(r'\n  \.(win|lost) \.\w+ (.*?)\n    0x[0-9a-f]+ \d+', ''.join(v for k, v in lean.items() if '/Library/Part' in k), re.S)
def depth(t):
    st, best = [], 0
    for x in re.finditer(r'\(\.node|\(|\)', t):
        if x.group() == ')': st.pop()
        else: st.append(x.group() != '(')
        best = max(best, sum(st))
    return best
d = [depth(t) for _, t in lib]
def key(p):    # part number, so that Parts 0 to 5 (the search) come first
    return int(re.search(r'Part(\d+)', p).group(1))
def image(n, files, colours):
    r, q = 0, (7 if files else 0) ^ (56 if colours else 0)
    for i in range(64):
        x = n >> 16 * i & 0xffff
        if colours: x = x & 1 | x >> 6 & 0x7e | (x & 0x7e) << 6
        r |= x << 16 * (i ^ q)
    return r
parts = {key(k): [(a, c, int(h, 16)) for a, c, h in re.findall(r'\n  \.(win|lost) \.(\w+) .*?\n    0x([0-9a-f]+) \d+', v, re.S)] for k, v in lean.items() if '/Library/Part' in k}
base = [e for k in range(6) for e in parts[k]]; every = [e for k in sorted(parts) for e in parts[k]]
other = {'white': 'black', 'black': 'white'}
orbit = {(a, other[c] if y else c, image(n, x, y)) for a, c, n in base for x in (0, 1) for y in (0, 1)}
check('library: 3000 boxes and exactly their 8716 further images, no duplicates', len(base) == 3000 and len(every) == len(set(every)) == 11716 and set(every) == orbit,
      '11\\,716 such certificates', 'library of 11\\,716 boxes', 'This gave 3000 boxes', '8716 further boxes')
check('library: 2836 boxes already mated, 8880 with one move', len(d) == 11716 and d.count(0) == 2836 and d.count(1) == 8880, '2836 boxes', 'other 8880')
pos = [depth(t.split(' true ', 1)[1].split('0x')[0]) for t in rd(R, 'ChessSolve/Positions.lean').split('theorem pos')[1:]]
check('100 single positions, mates in 1 to 5', len(pos) == 100 and set(pos) == {1, 2, 3, 4, 5}, '100 single positions', 'one to five moves', 'at most 5 moves')
enc = [len(re.findall(r'^  \(\d+, \d+, 0x', v, re.M)) for k, v in sorted(lean.items()) if '/Enclosed/Part' in k]
check('enclosed kings: 928 boxes for each side to move', enc == [464] * 4, '2\\cdot928')
ax = rd(here, 'data/axioms.txt')
check('axioms and list lengths as printed by Lean (data/axioms.txt)', ax.count('[propext, Classical.choice, Quot.sound]') == 20 and '(11716, 928, 928, 67)' in ax, '67 listed positions')
check('no sorry, native_decide or axiom in ChessSolve', not re.search(r'\b(sorry|native_decide)\b|^axiom', src, re.M))
b = int(re.search(r'def cornerDraw : Raw := ⟨(0x[0-9a-f]+), \.white', src).group(1), 16)
check('the drawn position: Kd6, Pa6, Kb8', {i: b >> 4 * i & 15 for i in range(64) if b >> 4 * i & 15} == {40: 1, 43: 6, 57: 12} and
      all(x in tex for x in (r'(3.5,5.5){K}', r'(.5,5.5){P}', r'(1.5,7.5){K}')))
fig = subprocess.run([sys.executable, os.path.join(here, 'boxfig.py')], capture_output=True, text=True).stdout.strip()
import boxfig; m = boxfig.counts()[4]
check('box figure equals entry 37 of the library', fig in tex and max(bin(x).count('1') for x in m) == 12 and
      max(bin(m[i]).count('1') for i in [*range(8), *range(56, 64)]) == 10 and m[14] == m[23] == 0xc00 and m[7] == 0x40, 'At most 12 contents', 'at most 10 on')
check('Rules.lean has 231 lines', rd(R, 'ChessBound/Rules.lean').count('\n') == 231, '231 lines')
claim('64 squares 13 possible 1024 bits'); check('box format: 64 squares, 13 contents, 16 bits each', 64 * 16 == 1024 and '13-bit mask' in src and '16 bits per square' in src, '1024 bits', '13 possible contents')
first, low = rd(R, 'paper/paper.tex'), int(re.search(r'theorem reachable_card_lower : ∃ g : Fin (\d+)', rd(R, 'ChessBound/LowMain.lean')).group(1))
up = int(re.search(r'theorem reachable_card_joint.*?Fin (\d+)', rd(R, 'ChessBound/R5Final.lean'), re.S).group(1))
check('first paper: 9.90e44 and 1.69e30 (paper and Lean statements)', '9.90\\times 10^{44}' in first and '1.69\\times 10^{30}' in first and f'{up/1e44:.2f}' == '9.90' and f'{low/1e30:.2f}' == '1.69', '9.90\\times10^{44}', '1.69\\times10^{30}')
na = rd(here, 'data/nanoda.txt')
lo = rd(R, 'research/solve/checks/library.txt')
check('nanoda and axioms of library_sound (research/solve/checks/library.txt)', 'Checked 3319 declarations with no typechecker errors (library_sound' in lo and "'Chess.Box.library_sound' depends on axioms: [propext, Classical.choice, Quot.sound]; library.length = 11716" in lo)
check('nanoda: theorems rerun here (data/nanoda.txt) or named in REPORT.md', all(n.replace('Box.', '') in na + rep for n in
      ['solve_sound', 'accept_sound', 'Wins.length_lt', 'WinsD.wins', 'holds_iff', 'draw_iff', 'not_both', 'queen_mate', 'corners', 'box_sound', 'lost_sound', 'corner_draw', 'mate_possible', 'Bare.not_wins', 'library_sound', 'enclosedW_sound', 'enclosedB_sound']))

# ---- 3. samples
c = rd(here, 'data/cover_images.txt')
cov = lambda t, x: re.search(x + r'.*?boxes (\d+) test (\d+) covered ([\d.]+) \+- ([\d.]+), about (\S+)', t, re.S).groups()
full, one = cov(lo, 'IM=1'), cov(c, r'IM=1 \(1 images\) lib3000.b')
check('coverage of the 11716 boxes proved in Lean', full == ('11716', '56743', '0.00572', '0.00062', '2.76e+42'), '0.57\\%\\pm0.06\\%', '2.8\\times10^{42}', '56\\,743 legal positions')
check('coverage of the 3000 boxes without images', one[:4] == ('3000', '56743', '0.00174', '0.00035'), '3000 boxes without their images cover $0.17\\%\\pm0.04\\%$')
if os.path.isdir(W + '/box'):
    check('325 covered positions in the second sample', sum(1 for _ in open(W + '/box/cov.fen')) == 325, 'all 325 positions')
else: show('SKIPPED', '325 covered positions'); claim('325')

# ---- 3b. the checker for every position and the random sample
import lzma, tempfile
raw = lzma.open(R + '/research/solve/census/sample10000.txt.xz', 'rt').read()
S = [l.split('\t') for l in raw.splitlines()]; won = [l for l in S if l[1] in 'WL']
macro = lambda n: re.search(rf'\\newcommand{{\\{n}}}{{(.*?)}}\s*(?:%|\n)', tex).group(1).replace('\\,', '')
check('sample: 10000 positions, 5669 with a tree', len(S) == int(macro('nSample')) and len(won) == int(macro('nProved')) and f'{100*len(won)/len(S):.1f}\\%' == macro('shareSample'))
claim(macro('nSample') + ' ' + macro('nProved'))
check('sample: side to move wins, other side wins, undecided', [sum(l[1] == x for l in S) for x in 'WL?'] == [2806, 2863, 4331], 'in 2806 of them', 'in 2863 the other', 'other 4331 positions')
check('sample: moves in the trees', sum(len(re.findall(r'\b[a-h][1-8][a-h][1-8][qrbn]?\b', l[3])) for l in won) == 766184, '766\\,184 moves')
def winner_moves(t):
    st, best = [], 0
    for x in re.finditer(r'\(m|\(r|\)', t):
        if x.group() == ')': st.pop()
        else: st.append(x.group() == '(m')
        best = max(best, sum(st))
    return best
wm = [winner_moves(l[3]) for l in won]; hist = [wm.count(k) for k in range(15)] + [sum(k > 14 for k in wm)]
check('sample: the bars of the figure, longest tree', hist == [int(x.split('/')[1]) for x in macro('bars').split(',')] and max(wm) == 24, 'longest tree needs 24 moves', 'At 0 the position')
exe = R + '/.lake/build/bin/solvecheck'
if os.path.exists(exe):
    newer = all(os.path.getmtime(exe) >= os.path.getmtime(R + '/' + f) for f in ('SolveCheck.lean', 'ChessSolve/Solver.lean', 'ChessSolve/FastPos.lean', 'ChessSolve/Fast.lean', 'ChessBound/Rules.lean'))
    o = subprocess.run([exe, '-q'], input=raw, capture_output=True, text=True).stdout.strip()
    check('sample: the compiled checker, run now: ' + o, o == '10000 positions, 5669 with a proved winner, 0 rejected' and newer)
else: show('SKIPPED', 'sample: compiled checker not built')
if os.path.isdir(W + '/census'):
    F = [l.split() for l in open(W + '/census/s10k.txt')]; pool = set(open(W + '/census/legal.txt'))
    w = [1 / int(f[-1]) for f in F]; T = sum(w); p = sum(x for x, l in zip(w, S) if l[1] != '?') / T
    err = 1.96 * math.sqrt(p * (1 - p) * sum(x * x for x in w)) / T
    check('sample: drawn from the 112754 legal positions, same order', len(pool) == 112754 and all(l in pool for l in open(W + '/census/s10k.txt')) and all(f[:4] == l[0].split()[:4] for f, l in zip(F, S)), '112\\,754 legal positions')
    check('sample: weighted share for all legal positions', f'{100*p:.1f}\\%\\pm{100*err:.1f}\\%' == macro('shareAll')); claim('56.8 1.0')
    T = X = 0
    for l in pool:
        f = l.split(); x = 1 / int(f[-1]); T += x
        e = lambda cs: sum(max(f[0].count(k) - z, 0) for k, z in zip(cs, (1, 2, 2, 2)))
        X += x * (min(e('QRNB'), e('qrnb')) >= 2)
    check('two promoted men on each side', f'{100*X/T:.0f}' == '96', 'about 96\\%')
else: show('SKIPPED', 'sample: weights'); claim('112754 56.8 1.0 96')
check('SolveCheck.lean has 78 lines', rd(R, 'SolveCheck.lean').count('\n') == 78, 'program of 78 lines')
check('python-chess confirms 1000 random trees (data/python_chess.txt)', '1000 of 1000 trees confirmed' in rd(here, 'data/python_chess.txt'), '1000 of the trees')
check('guided search: 6 of 33', 'solved 6 of 33' in rep, '6 of 33 undecided', doc=True)
check('43% undecided', round((len(S) - len(won)) / 100) == 43, 'other 43\\%')

# ---- 4. chess on 5x5
data = tex[tex.index('\\newcommand{\\branchrows}'):tex.index('% ---- end of the 5x5 block')]
rows5 = [(m[0].strip(), m[1], int(m[2].replace('\\,', '')), int(m[3].replace('\\,', '')), m[4]) for m in re.findall(r'^(1\.[^&]*)&\s*(\w+)\s*&\s*([\d\\,]+?)\s*&\s*([\d\\,]+?)\s*&\s*(yes|no)', data, re.M)]
out, stem = {}, lambda m: m[2:].replace(' ', '-')     # 1.a3 Nxa3 -> a3-Nxa3
for f in glob.glob(R + '/research/solve/mini/checks/*.txt'):
    t = rd(f); m = re.search(r'start position: (\S+) ([wb])\nset (\d+) positions, (\d+) replies.*covered: yes\nVERIFIED', t)
    if m: out[os.path.basename(f)[:-4]] = m.groups()
check(f'5x5 table equals the checker output in mini/checks ({len(rows5)} rows)', {stem(r[0]): (r[1][0].lower(), str(r[2]), str(r[3])) for r in rows5} == {k: v[1:] for k, v in out.items()})
check('5x5: saved pyffish output (1.a3 d3, 1.a3 e3)', all(rd(R, f'research/solve/mini/checks/pyffish_{x}.txt').startswith('20000 positions agree') for x in ('a3-d3', 'a3-e3')))
check('5x5: which lists were sampled with pyffish', all(('pyffish' in l) == (r[4] == 'yes') for r in rows5 for l in mini.splitlines() if l.startswith(f'| After {r[0]} {r[1]} never')), doc=True)
claim(' '.join(f'{r[2]} {r[3]}' for r in rows5))
z = lambda f: sum(1 for _ in gzip.open(f))
check('5x5: size of the published list', z(R + '/research/solve/mini/data/a3-Nc3.txt.gz') == dict((r[0], r[2]) for r in rows5)['1.a3 Nc3'])
files = {'1.a3 d3': 'w_P2p1', '1.a3 e3': 'w_P3p', '1.a3 Nxa3': 'w_4n', '1.Na3': 'b_4N', '1.Nc3': 'b_2N2', '1.b3': 'b_3P1'}     # add new branches here
for k, f in files.items():
    p = f'{W}/mini/br/{f}.txt'
    if os.path.exists(p): check(f'5x5: number of lines of {f}.txt', sum(1 for _ in open(p, 'rb')) == dict((r[0], r[2]) for r in rows5)[k])
    else: show('SKIPPED', f'5x5: {p}')
for r in rows5:
    if r[0] not in files and r[0] != '1.a3 Nc3': show('WRONG', f'5x5: no data file given for {r[0]}, add it to files')
ck = rd(here, 'data/check_a3-Nc3.txt')
claim('1')   # lengths 1 to 5 of the move sequences
check('5x5: checker rerun on 1.a3 Nc3', '164792 positions, 224082 replies' in ck and 'VERIFIED' in ck and '20000 positions agree' in ck, '20\\,000 positions')
num = ['zero', 'one', 'two', 'three', 'four', 'five', 'six', 'seven', 'eight', 'nine', 'ten', 'eleven', 'twelve', 'thirteen', 'fourteen']
mac = lambda n: re.search(rf'\\newcommand{{\\{n}}}{{(.*)}}', tex).group(1).split('}')[0]
w, bl = sum(r[1] == 'White' for r in rows5), sum(r[1] == 'Black' for r in rows5)
check('5x5: number words in the macros', [mac(x) for x in ('nBranches', 'nWhiteDone', 'nBlackDone', 'nWhiteOpen', 'nBlackOpen', 'nFairyChecked')] ==
      [num[x] for x in (w + bl, w, bl, 7 - w, 7 - bl, sum(r[4] == 'yes' for r in rows5))])
res = tex[tex.index('\\newcommand{\\whiteBranches}'):tex.index('\\newcommand{\\nFairyChecked}')].splitlines()
check('5x5: branches named in the main result', [re.findall(r'\\textup{(.*?)}', l) for l in res if 'Branches}' in l] == [[r[0] for r in rows5 if r[1] == s] for s in ('White', 'Black')])
check('5x5: table closure for both sides (mini/checks/tables_*.txt)', [rd(R, f'research/solve/mini/checks/tables_{x}.txt').strip() for x in 'wb'] ==
      ['table positions safe for w: 713641360, failures 0', 'table positions safe for b: 204839110, failures 0'], '713\\,641\\,360 and 204\\,839\\,110')
try:
    import pyffish as f
    s0 = 'rnbqk/ppppp/5/PPPPP/RNBQK w - - 0 1'
    def perft(p, d):
        l = f.legal_moves('gardner', p, [])
        return len(l) if d == 1 else sum(perft(f.get_fen('gardner', p, [m]), d - 1) for m in l)
    check('5x5: move counts and seven replies to 1.a3 (pyffish)', [perft(s0, i) for i in range(1, 6)] == [7, 53, 506, 4775, 52512] and
          perft(f.get_fen('gardner', s0, ['a2a3']), 1) == 7, '7, 53, 506, 4775 and 52\\,512')
    board = lambda ms: f.get_fen('gardner', s0, ms).split()[0]
    mir = lambda b: '/'.join(x[::-1] for x in b.split('/'))
    def uci(ms):       # the few moves used in the table: a pawn move "a3" or a knight move "Nc3", "Nxa3"
        r, p = [], s0
        for m in ms:
            c = [u for u in f.legal_moves('gardner', p, []) if f.get_san('gardner', p, u) == m]; assert len(c) == 1, (m, c)
            r += c; p = f.get_fen('gardner', p, c)
        return r
    sans = lambda p: {f.get_san('gardner', p, m) for m in f.legal_moves('gardner', p, [])}
    lst = lambda n: set(re.split(r', | and ', mac(n)))
    done = lambda s: {r[0].split()[-1] if s == 'White' else r[0][2:] for r in rows5 if r[1] == s}
    check('5x5: the open branches named in the text are all legal moves that are not in the table', lst('whiteOpen') == sans(f.get_fen('gardner', s0, ['a2a3'])) - done('White')
          and {x[2:] for x in lst('blackOpen')} == sans(s0) - done('Black'))
    check('5x5: the four branches with a knight move', sum('N' in r[0] for r in rows5) == 4, 'In the four branches that begin with a knight move of the opponent')
    check('5x5: the checked start positions are those after the named moves', all(out[stem(r[0])][0] in (b := board(uci(r[0][2:].split())), mir(b)) for r in rows5))
except ImportError: show('SKIPPED', '5x5: pyffish not installed'); claim('53 506 4775 52512')
fit = subprocess.run([sys.executable, os.path.join(here, 'data/cost_fit.py')], capture_output=True, text=True).stdout
co = {k: 2 ** float(v) for k, v in re.findall(r'(O[PNBRQ]) (-?[\d.]+)', fit)}
if co:
    check('5x5: cost model refitted from data/cost_*.txt', fit.startswith('64071 ') and f"{float(re.search(r'R2 ([0-9.]+)', fit).group(1)):.2f}" in ('0.23', '0.24') and
          f"{co['OP']:.1f}" == '1.2' and min(co[k] for k in co if k != 'OP') > 1.55 and max(co.values()) < 2.05, '64\\,071 positions', 'by 1.6 to 2.0', 'pawn by 1.2', '24\\% of the variance')
else: show('SKIPPED', '5x5: cost model, numpy missing'); claim('64071 1.6 2.0 1.2 24')

# ---- 5. numbers whose source this script does not read
listed('first version of the library: 75 of 3000 boxes rejected', 'REPORT.md, "A bug found by Lean"; no saved output', 'rejected 75 of the 3000 boxes')
listed('35 ms for each move in the kernel', 'REPORT.md, "Boxes"; time measurement', 'about 35 milliseconds')
listed('build time of ten minutes', 'REPORT.md and README.md; one time measurement', 'about ten minutes')
listed('Stockfish: 65% of 200 positions', 'REPORT.md, "Results by sampling"; no saved output', 'about 65\\% of 200')
listed('15 seconds for the sample', 'time measurement, REPORT.md; 14.8 s of processor time in a rerun on 29 December 2026', 'about 15 seconds')
listed('all 637 and all 325 mates confirmed by a separate search', 'REPORT.md; no saved output')
listed('4.82e44 legal positions, 95% confidence', 'Tromp, ChessPositionRanking, README', '4.82\\times10^{44}', '95\\% confidence')
claim('4.8\\times10^{44}')
listed('9e18 positions of 5x5 chess', 'arXiv 1307.7118, abstract', '9\\times10^{18}')
listed('Othello: 1e28 positions, 1.5e18 searched', 'arXiv 2310.19387, abstract and table 1', '10^{28}', '1.5\\times10^{18}')

# ---- 6. every number of the text must be claimed
body = tex[tex.index('\\begin{abstract}'):tex.index('\\begin{thebibliography}')]
body = re.sub(r'\\begin\{(tikzpicture|lstlisting)\}.*?\\end\{\1\}', ' ', body, flags=re.S)
body = re.sub(r'\\(cref|Cref|cite|label|url|href|begin|ref)\{[^}]*\}(\{[^}]*\})?', ' ', body)
body = re.sub(r'1\.(?=[a-eNBRQKx])', ' ', body).replace('\\,', '')
body = re.sub(r'\b[a-h][1-8]\b|N?x?[a-e][1-5]\b|5x5|V_1|C\+\+|HOL4|Lean~?4|SHA-256|CC BY 4\.0|License 2\.0|SAT', ' ', body)
body = body.replace('n+1', ' ').replace('4\\,', '')
un = sorted({x for x in re.findall(r'(?<![\w.])\d+(?:\.\d+)?', body) if x not in claimed and x not in ('2013', '2025')})
show('WRONG' if un else 'ok', f'numbers in the text without a check: {un or "none"}')
bad and print(f'\n{bad} problem(s)'); not bad and print('\nall checks passed')
sys.exit(bool(bad))
