"""Recompute the bound from the formula in the paper, independently of the Lean code.

Usage: python3 recompute.py
Checks the result against the numeral in ChessBound/Main.lean.
"""
import re, os
from math import comb
from collections import defaultdict
from functools import lru_cache
from itertools import product

def monus(x, y): return max(x - y, 0)
def mono(n, b): return comb(n // 2, b) + comb(n - n // 2, b) if b >= 2 else 0

@lru_cache(None)
def A(n):
    """{(k, e): number of ways} for one side's men other than king and pawns on n squares."""
    out = defaultdict(int)
    for b in range(11):
        for s in (0, 1):
            w0 = mono(n, b) if s else comb(n, b) - mono(n, b)
            if w0 == 0: continue
            for q in range(10):
                for r in range(11):
                    for t in range(11):
                        e = monus(q, 1) + monus(r, 2) + monus(t, 2) + monus(b, 2) + s
                        if e > 8 or b + q + r + t > n: continue
                        out[b + q + r + t, e] += (w0 * comb(n - b, q) * comb(n - b - q, r)
                                                  * comb(n - b - q - r, t))
    return dict(out)

@lru_cache(None)
def M(a, b, m, x, n):
    """Ways to place both sides' other men on n squares; x men are already placed."""
    tot = 0
    for (k, e), u in A(n).items():
        if a + e > 8: continue
        for (l, f), v in A(n - k).items():
            if b + f <= 8 and x + k + l + 2 * (a + b) + e + f <= 40 + m: tot += u * v
    return tot

def match(col):
    w = m = 0
    for c in col:
        if c == 'w': w += 1
        elif c == 'b' and w: w -= 1; m += 1
    return m

def pawns(ep=None):
    """{(a, b, m): number of pawn structures}. ep = (f, g): the black pawn that just advanced
    is on file f, rank 5, with ranks 6 and 7 empty; a white pawn is on file g, rank 5."""
    tab = {(0, 0, 0): 1}
    for f in range(8):
        cols = defaultdict(int)
        for col in product('.wb', repeat=6):          # ranks 2..7
            if ep and f == ep[0] and (col[3] != 'b' or col[4] != '.' or col[5] != '.'): continue
            if ep and f == ep[1] and col[3] != 'w': continue
            cols[col.count('w'), col.count('b'), match(col)] += 1
        new = defaultdict(int)
        for (a, b, m), u in tab.items():
            for (c, d, k), v in cols.items():
                if a + c <= 8 and b + d <= 8: new[a + c, b + d, m + k] += u * v
        tab = new
    return tab

def count(tab, fixed_empty, men_w, men_b):
    """men_w, men_b: prescribed king and rooks (0 = king is free)."""
    tot = 0
    for (a, b, m), t in tab.items():
        n = 64 - a - b - fixed_empty - men_w - men_b
        ways = 1
        if men_w == 0: ways *= n; n -= 1
        if men_b == 0: ways *= n; n -= 1
        x = (men_w or 1) + (men_b or 1)
        tot += t * ways * M(a, b, m, x, n)
    return tot

rights = [(0, 1), (2, 2), (3, 1)]                    # (prescribed men, number of right sets)
plain = castle = ep = 0
P = pawns()
for w, i in rights:
    for b, j in rights:
        c = i * j * count(P, 0, w, b)
        if w == b == 0: plain = c
        else: castle += c
pairs = [(f, g) for f in range(8) for g in (f - 1, f + 1) if 0 <= g < 8]
E = defaultdict(int)                                 # Black has just advanced a pawn
for p in pairs:
    for key, v in pawns(p).items(): E[key] += v
# White has just advanced a pawn: reverse the ranks and swap the colours. This gives a slightly
# different number, because the bound places White's men first (see `mono`).
E2 = {(b, a, m): v for (a, b, m), v in E.items()}
for w, i in rights:
    for b, j in rights: ep += i * j * (count(E, 2, w, b) + count(E2, 2, w, b))
total = 2 * (plain + castle) + ep
print('plain   (both sides)', 2 * plain)
print('castling(both sides)', 2 * castle)
print('ep      (both sides)', ep)
print('total               ', total)
src = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'ChessBound', 'Main.lean')).read()
lean = {int(x) for x in re.findall(r'Fin (\d{40,})', src)}
print('matches Main.lean' if lean == {total} else f'MISMATCH with {lean}')
