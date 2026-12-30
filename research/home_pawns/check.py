"""Compare the ternary traversal against both existing baselines."""
import ast
import re
import resource
import subprocess
import time
from math import comb
from pathlib import Path
from tempfile import TemporaryDirectory


def run(*args):
    start = time.monotonic()
    result = subprocess.run(args, stdout=subprocess.PIPE, text=True, check=True)
    print(args[0], '%.2fs' % (time.monotonic()-start))
    return result.stdout


def require(condition, message):
    if not condition:
        raise ValueError(message)


def candidate_counts(blocked):
    """Count the Lean candidate predicate by square colour, without a search."""
    totals = [0]*16
    double = [0]*16
    exceptional = [0]*16

    def rights(r):
        return sum(1 << i for i in range(4) if r // (3**i) % 3 == 0)

    for index in blocked:
        exceptional[rights(index // (780*780))] += 1

    for r in range(81):
        mask = rights(r)
        # There are 20 free squares of each colour before placing rooks.
        # a1 and h8 are dark. A shifted rook flips colour.
        occupied_dark = sum((i in (0, 3)) != (r // (3**i) % 3 == 2)
                            for i in range(4))
        d, l = 20-occupied_dark, 16+occupied_dark
        for turn in (0, 1):
            # White to move cannot already attack e8 from d6 or f6.
            # Black to move cannot already attack e1 from d3 or f3.
            a, b = (d-2, l) if turn == 0 else (d, l-2)
            for i in range(3):
                first = comb(a, i) * comb(b, 2-i)
                for j in range(3):
                    if (occupied_dark+i+j) % 2 == turn:
                        totals[mask] += first * comb(d-i, j) * comb(l-2+i, 2-j)
                # Both checking knights are on squares of the same colour.
                # Fix that pair, leaving both pairs of approaches unavailable.
                if (occupied_dark+i) % 2 == turn:
                    double[mask] += comb(d-2, i) * comb(l-2, 2-i)
    return totals, double, exceptional


def compare(folder):
    rank, base = folder/'rank', folder/'base'
    run('g++', '-O3', '-std=c++17', '-Wall', '-Wextra', '-Werror',
        'research/home_pawns/rank.cpp', '-o', rank)
    run('g++', '-O3', '-std=c++17', 'research/exact/m0.cpp', '-o', base)
    answer = run(rank)
    baseline = run(base)
    naive = ast.literal_eval(run('python3', 'research/exact/naive_m0.py'))
    print(answer, end='')
    line, doubles, blocked, _, *rows = answer.splitlines()
    indices = list(map(int, blocked.split()[1:]))
    require(indices == sorted(set(indices)), 'duplicate or unsorted blocked keys')
    data = Path('ChessBound/HomePawns/Blocked.lean').read_text()
    between = data.split('def blocked : List Index := [', 1)[1].split(']', 1)[0]
    require(indices == list(map(int, between.split(','))), 'blocked certificate changed')
    predicted, checks, exceptions = candidate_counts(indices)
    require(sum(checks) == int(doubles.split()[1]), 'double-check count differs')
    counts = list(map(int, line.split()[1:]))
    require(counts == list(map(int, baseline.splitlines()[0].split()[1:])),
            'BFS layers differ')
    require(len(naive) == 10 and naive == counts[:10], 'nine-ply mismatch')
    masks = [tuple(map(int, x)) for x in re.findall(r'^rights (\d+): (\d+)$',
                                                    baseline, re.M)]
    require(len(rows) == len(masks) == 16, 'missing rights buckets')
    valid = parity = dead = total = 0
    for i, row in enumerate(rows):
        mask, v, p, n, r, depth = map(int, row.split())
        require(mask == i and masks[i] == (mask, r), f'bucket {i} differs')
        require(p == n+r and 0 <= depth < len(counts), f'inconsistent bucket {i}')
        require(p == predicted[i] and n == checks[i]+exceptions[i],
                f'square-colour count differs for mask {i}')
        valid, parity, dead, total = valid+v, parity+p, dead+n, total+r
    require(int(doubles.split()[1]) + len(indices) == dead, 'exclusion total differs')
    require(sum(counts) == total, 'layers disagree with bucket sum')
    require(f'reachable {total} parity violations 0' in baseline.splitlines(),
            'baseline total or parity mismatch')
    require(f'valid {valid} valid+parity {parity} unreachable among them {dead}'
            in baseline.splitlines(), 'baseline candidate sets differ')
    require(f'of these: no last move {dead}, other 0' in baseline.splitlines(),
            'last move mismatch')
    print('square-colour formula', sum(predicted), 'minus', sum(checks),
          'minus', sum(exceptions), '=', sum(predicted)-sum(checks)-sum(exceptions))
    print('totals', valid, parity, dead, total)
    print('All rights masks and layers agree. Python covers nine plies.')
    print('largest child RSS (Linux KiB)', resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)


if __name__ == '__main__':
    with TemporaryDirectory() as tmp:
        compare(Path(tmp))
