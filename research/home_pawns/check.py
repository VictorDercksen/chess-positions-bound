"""Compare the ternary traversal against both existing baselines."""
import ast
import re
import resource
import subprocess
import time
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


def compare(folder):
    rank, base = folder/'rank', folder/'base'
    run('g++', '-O3', '-std=c++17', '-Wall', '-Wextra', '-Werror',
        'research/home_pawns/rank.cpp', '-o', rank)
    run('g++', '-O3', '-std=c++17', 'research/exact/m0.cpp', '-o', base)
    answer = run(rank)
    baseline = run(base)
    naive = ast.literal_eval(run('python3', 'research/exact/naive_m0.py'))
    print(answer, end='')
    line, _, *rows = answer.splitlines()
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
        valid, parity, dead, total = valid+v, parity+p, dead+n, total+r
    require(sum(counts) == total, 'layers disagree with bucket sum')
    require(f'reachable {total} parity violations 0' in baseline.splitlines(),
            'baseline total or parity mismatch')
    require(f'valid {valid} valid+parity {parity} unreachable among them {dead}'
            in baseline.splitlines(), 'baseline candidate sets differ')
    require(f'of these: no last move {dead}, other 0' in baseline.splitlines(),
            'last move mismatch')
    print('totals', valid, parity, dead, total)
    print('All rights masks and layers agree. Python covers nine plies.')
    print('largest child RSS (Linux KiB)', resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)


if __name__ == '__main__':
    with TemporaryDirectory() as tmp:
        compare(Path(tmp))
