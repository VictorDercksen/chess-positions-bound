"""Candidate counts for the S7 region. Lean independently checks the bound.

Adapted from research/low2/count2.py on low2. Group identical states by
multiplicity. The six entries per side count QR, N, R, QRN, and bishops
on dark and light squares. All arithmetic below uses Python integers.
"""
from collections import Counter
from functools import cache
from itertools import product
from math import comb

KINDS = {48: 0, 4: 1, 16: 2, 52: 3, 3072: 6, 256: 7, 1024: 8, 3328: 9}
PAIRS = [(1, 1), (1, 2), (2, 1)]
KNIGHT_FAMILY = 105500741981345928394268


def states(items):
    counts = Counter({(0,) * 12: 1})
    for squares, rows in items:
        new = Counter()
        for old, ways in counts.items():
            for row in rows:
                s = list(old)
                for sq, value in zip(squares, row, strict=True):
                    if value == 1:
                        continue
                    if value in (8, 512):
                        k = (4 if value == 8 else 10) + (sq // 8 + sq % 8) % 2
                    else:
                        k = KINDS[value]
                    s[k] += 1
                new[tuple(s)] += ways
        counts = new
    return counts


@cache
def kinds(o, x, q, r, n):
    if o:
        return kinds(o-1, x, max(0, q-1), r, n) + kinds(o-1, x, q, max(0, r-1), n)
    if x:
        return (kinds(0, x-1, max(0, q-1), r, n) + kinds(0, x-1, q, max(0, r-1), n)
                + kinds(0, x-1, q, r, max(0, n-1)))
    return int(q == r == n == 0)


@cache
def occupied(i, j):
    # At most thirteen men in the two windows together, c3 already assigned.
    return sum(comb(16, a) * comb(16, b) * comb(7, i-a) * comb(8, j-b)
               for a in range(min(i, 13)+1) for b in range(min(j, 13-a)+1))


@cache
def placements(total, dw, db, lw, lb):
    return sum(occupied(i, total-i) * comb(i, dw) * comb(i-dw, db)
               * comb(total-i, lw) * comb(total-i-lw, lb)
               for i in range(dw+db, total-lw-lb+1))


def terms(state):
    w, b = state[:6], state[6:]
    total = 26 - sum(state)
    for (wd, bd), (wl, bl) in product(PAIRS, repeat=2):
        dw, db, lw, lb = wd-w[4], bd-b[4], wl-w[5], bl-b[5]
        x, y = 13-sum(w)-dw-lw, 13-sum(b)-db-lb
        if min(dw, db, lw, lb, x, y) < 0:
            continue
        yield ((total, dw, db, lw, lb), (x+y, x),
               (w[0], w[3]+x, 3, max(0, 2-w[2]), max(0, 2-w[1])),
               (b[0], b[3]+y, 2, max(0, 2-b[2]), max(0, 2-b[1])))


@cache
def value(state):
    return sum(placements(*z) * comb(*c) * kinds(*w) * kinds(*b)
               for z, c, w, b in terms(state))


def count(items):
    return sum(n * value(s) for s, n in states(items).items())
