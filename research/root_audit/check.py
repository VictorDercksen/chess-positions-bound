"""Rebuild and replay three depth-indexed graphs. Run from the repo root."""
import argparse
import hashlib
import json
import resource
import subprocess
import sys
import time
from collections import Counter
from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory

sys.dont_write_bytecode = True
from build import build

HERE = Path(__file__).resolve().parent
CASES = [('opening', None, 2), ('white', 'w', 4), ('black', 'b', 4)]


def require(ok, why):
    if not ok:
        raise ValueError(why)


def oracle(keys):
    # Direct evaluation of legal/apply. No moves or labels supplied by search.
    subprocess.run(['lake', 'build', 'ChessBound.Rules'], check=True)
    result = subprocess.run(['lake', 'env', 'lean', '--run', HERE/'Replay.lean'],
                            input=''.join(k+'\n' for k in keys), text=True,
                            stdout=subprocess.PIPE, check=True)
    root, *rows = result.stdout.splitlines()
    table = {}
    for k, row in zip(keys, rows, strict=True):
        status, *tokens = row.split()
        require(status in ('check', 'safe'), 'bad oracle output')
        moves = dict(x.split(':') for x in tokens)
        require(len(moves) == len(tokens), 'duplicate oracle move')
        table[k] = (status, moves)
    return root, table


def order(move):
    src, dst, promo = move.split(',')
    return int(src), int(dst), promo


def replay(graph, side, end, root, table):
    paths = Counter({root: 1})
    layers = graph['layers']
    require(len(layers) == len(graph['paths']) == end+1, 'wrong depth')
    frontier = []
    for d, layer in enumerate(layers):
        require(set(layer) == set(paths), 'missing or unreachable node')
        require(sum(paths.values()) == graph['paths'][d], 'wrong path count')
        following = Counter()
        for key, (label, edges) in layer.items():
            status, legal = table[key]
            if not legal:
                want = 'mate' if status == 'check' else 'stalemate'
            elif d == end:
                want = 'open'
                frontier.append(key)
            else:
                want = 'expand'
            require(label == want, 'false label')
            required = set()
            if want == 'expand':
                required = {min(legal, key=order)} if key[64] == side else set(legal)
            actual = set()
            for move, child in edges:
                require(move in legal, 'illegal move')
                require(move not in actual, 'duplicate edge')
                actual.add(move)
                target = legal[move]
                for field, part in [('board', slice(64)), ('turn', 64),
                                    ('rights', slice(65, 69)), ('ep', slice(69, None))]:
                    require(child[part] == target[part], 'wrong ' + field)
                following[child] += paths[key]
            require(not actual - required, 'extra edge')
            require(not required - actual, 'missing edge')
        paths = following
    require(frontier, 'empty frontier')
    return ''.join(k+'\n' for k in sorted(frontier)).encode('ascii')


def controls(graph, side, root, table):
    def reject(reason, change):
        copy = deepcopy(graph)
        change(copy['layers'])
        try:
            replay(copy, side, 4, root, table)
        except ValueError as e:
            require(str(e) == reason, f'expected {reason}, got {e}')
            print('  rejected', reason)
            return
        raise ValueError('accepted ' + reason)

    def first(layers, depth):
        return next(iter(layers[depth].values()))

    own = 0 if side == 'w' else 1
    reject('missing edge', lambda x: first(x, 1-own)[1].pop())
    reject('illegal move', lambda x: first(x, own)[1][0].__setitem__(0, '0,0,-'))
    reject('duplicate edge', lambda x: first(x, 0)[1].append(first(x, 0)[1][0]))

    def extra(layers):
        k, (_, edges) = next(iter(layers[own].items()))
        m = next(m for m in table[k][1] if m != edges[0][0])
        edges.append([m, table[k][1][m]])
    reject('extra edge', extra)

    def alter(layers, index, value):
        edge = first(layers, 0)[1][0]
        edge[1] = edge[1][:index] + value + edge[1][index+1:]
    for field, i, val in [('board', 0, '.'), ('turn', 64, 'w'),
                          ('rights', 65, '0'), ('ep', 69, '20')]:
        reject('wrong ' + field, lambda x: alter(x, i, val))
    reject('false label', lambda x: first(x, 4).__setitem__(0, 'stalemate'))
    reject('missing or unreachable node', lambda x: x[4].popitem())


def run(out):
    start = time.monotonic()
    graphs = {}
    for name, side, depth in CASES:
        graph = build(side, depth)
        if name == 'opening':
            require(graph['paths'] == [1, 20, 400], 'perft mismatch')
        path = out / (name+'.json')
        path.write_text(json.dumps(graph, sort_keys=True, separators=(',', ':'))+'\n')
        graphs[name] = json.loads(path.read_text())
    keys = sorted({k for g in graphs.values() for layer in g['layers'] for k in layer})
    search = time.monotonic()
    root, table = oracle(keys)
    for name, side, depth in CASES:
        graph = graphs[name]
        data = replay(graph, side, depth, root, table)
        (out / (name+'.txt')).write_bytes(data)
        print(name, 'paths', graph['paths'], 'states', list(map(len, graph['layers'])))
        print('  frontier', data.count(b'\n'), 'sha256', hashlib.sha256(data).hexdigest())
        if side:
            controls(graph, side, root, table)
    print('Lean queries', len(keys), 'build %.2fs replay and controls %.2fs' %
          (search-start, time.monotonic()-search))
    print('peak RSS (Linux KiB), Python and largest child',
          *(resource.getrusage(who).ru_maxrss
            for who in (resource.RUSAGE_SELF, resource.RUSAGE_CHILDREN)))


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--save', type=Path, help='keep graphs in a new directory')
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        run(Path(tmp))
        if args.save:
            from shutil import copytree
            copytree(tmp, args.save)
