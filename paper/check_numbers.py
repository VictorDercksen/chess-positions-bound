"""Check the numbers and Lean names in paper.tex against their sources.

Integers of 40 or more digits must occur in the Lean sources or be a sum of numbers that do.
Every Lean name in the correspondence table must be declared. Run recompute.py as well.
"""
import re, os, glob
here = os.path.dirname(os.path.abspath(__file__)); root = os.path.join(here, '..')
tex = open(os.path.join(here, 'paper.tex')).read()
src = ''.join(open(f).read() for f in glob.glob(os.path.join(root, 'ChessBound', '*.lean')) if 'Tab' not in f or 'R5Table' in f)
val = lambda n: eval(re.search(rf'def {n} : Nat := ([\d +]+)', src).group(1))
plain, castle, ep, N = 2 * val('plainN'), val('castleN'), val('epN'), int(re.search(r'def N1 : Nat := (\d+)', src).group(1))
assert plain + castle + ep == N
safe = 2 * int(re.search(r'def safeN : Nat := (\d+)', src).group(1))
N2 = int(re.search(r'def N2 : Nat := (\d+)', src).group(1))
assert safe + castle + ep == N2
S5 = int(re.search(r'theorem special_card[^:]*:[^\n]*\n\s*(\d{40,})', src).group(1))
N3 = int(re.search(r'theorem inv_card3 : CardLE Inv (\d+)', src).group(1))
assert safe + S5 == N3
Nb = int(re.search(r'theorem bad_cardB[^\n]*\n\s*(\d{40,})', src).group(1))
N4 = int(re.search(r'theorem reachable_card_joint[^\n]*\n\s*Fin (\d+)', src).group(1))
good4 = N4 - S5 - 4 * Nb   # the 64 squares; the inequality itself is Chess.R5.total_le
assert good4 % 4 == 0
ok = {plain, castle, ep, N, safe // 2, safe, S5, N3, N4, good4}
big = {int(x) for x in re.findall(r'(?<!\d)\d{40,}(?!\d)', tex)}
L1 = int(re.search(r'theorem reachable_card_lower[^\n]*Fin (\d+)', src).group(1))
print('lower bound:', 'ok' if str(L1) in tex else 'WRONG')
print('long integers:', 'ok' if big == ok else f'CHECK {big ^ ok}')
table = tex[tex.index('This paper & Lean'):tex.index('\\caption{Statements')]
for name in re.findall(r'\\lean\{([^}]*)\}', table):
    n = name.replace('\\_', '_').split('.')[-1]
    print(f'{n:20}', 'ok' if re.search(rf'^(theorem|def|structure) (?:\w+\.)*{n}\b', src, re.M) else 'MISSING')
rounded = {'5.182': plain, '1.40': N3, '1.367': safe, '0.990': N4}
for k, v in rounded.items():
    d = len(k) - 2
    print(k, 'ok' if f'{v / 10**45:.{d}f}' == k else 'WRONG')
