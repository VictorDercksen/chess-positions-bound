"""Deterministic opening search. Only generate moves through ply four.

Neither side gets more than two moves. Castling would require clearing
both f and g (or b, c and d) first. A capturing pawn would need two
previous moves for en passant, and no pawn can promote this early.
The independent Lean replay has no such restrictions.
"""
from collections import Counter

START = "RNBQKBNRPPPPPPPP" + "." * 32 + "pppppppprnbqkbnrw1111-"
ROOK = ((1, 0), (-1, 0), (0, 1), (0, -1))
DIAG = ((1, 1), (1, -1), (-1, 1), (-1, -1))
KNIGHT = [(x, y) for x in (-2, -1, 1, 2) for y in (-2, -1, 1, 2)
          if abs(x * y) == 2]


def targets(board, src, attack=False):
    """Yield pseudo destinations, including the first occupied ray square."""
    q = board[src]
    kind = q.lower()
    x, y = src % 8, src // 8
    if kind == 'p':
        step = 8 if q == 'P' else -8
        for dx in (-1, 1):
            if 0 <= x + dx < 8 and (attack or board[src+step+dx] != '.'):
                yield src + step + dx
        if not attack and board[src+step] == '.':
            yield src + step
            if y == (1 if step > 0 else 6) and board[src+2*step] == '.':
                yield src + 2*step
        return
    directions = {'n': KNIGHT, 'b': DIAG, 'r': ROOK,
                  'q': ROOK + DIAG, 'k': ROOK + DIAG}[kind]
    for dx, dy in directions:
        u, v = x + dx, y + dy
        while 0 <= u < 8 and 0 <= v < 8:
            dst = 8*v + u
            yield dst
            if board[dst] != '.' or kind in 'kn':
                break
            u, v = u + dx, v + dy


def checked(board, white):
    king = board.index('K' if white else 'k')
    return any(king in targets(board, i, True) for i, q in enumerate(board)
               if q != '.' and q.isupper() != white)


def children(state):
    board = state[:64]
    white = state[64] == 'w'
    for src, q in enumerate(board):
        if q == '.' or q.isupper() != white:
            continue
        for dst in sorted(targets(board, src)):
            if board[dst] != '.' and board[dst].isupper() == white:
                continue
            after = list(board)
            after[src], after[dst] = '.', q
            if checked(after, white):
                continue
            touched = {src, dst}
            rights = ''.join('0' if king in touched or rook in touched else r
                             for r, king, rook in zip(state[65:69], (4, 4, 60, 60),
                                                      (7, 0, 63, 56)))
            ep = '-'
            if q.lower() == 'p' and abs(dst-src) == 16 and any(
                    i//8 == dst//8 and board[i] == q.swapcase()
                    for i in (dst-1, dst+1)):
                ep = str((src+dst)//2)
            yield [f'{src},{dst},-', ''.join(after) + ('b' if white else 'w') + rights + ep]


def build(protected, limit):
    if not 1 <= limit <= 4:
        raise ValueError("opening search supports 1 to 4 plies")
    paths = Counter({START: 1})
    layers = []
    counts = []
    for depth in range(limit+1):
        counts.append(sum(paths.values()))
        layer, following = {}, Counter()
        for key in sorted(paths):
            if depth == limit:
                layer[key] = ['open', []]
                continue
            edges = list(children(key))
            if not edges:
                label = 'mate' if checked(key[:64], key[64] == 'w') else 'stalemate'
            else:
                label = 'expand'
                if key[64] == protected:
                    edges = edges[:1]
            layer[key] = [label, edges]
            for _, child in edges:
                following[child] += paths[key]
        layers.append(layer)
        paths = following
    return {'layers': layers, 'paths': counts}
