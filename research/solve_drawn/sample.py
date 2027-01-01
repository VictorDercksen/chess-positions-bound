"""Optional arithmetic and stalemate smoke test. No reachability claims.

Run with python3 -B research/solve_drawn/sample.py from the repository root.
Uses the same opening data as opening.py and the chess package.
"""
from collections import Counter
from itertools import combinations_with_replacement
from math import factorial
from pathlib import Path
from random import Random
import re

import chess
from opening import line


def sample():
    rng = Random(8)
    groups = set()
    subtotal = Counter()
    tested = 0
    for promotions in combinations_with_replacement('QRN', 5):
        for knight in (True, False):
            path, _ = line(promotions, knight)
            board = chess.Board()
            for move in path[:-4]:
                assert board.is_legal(move)
                board.push(move)
            board.push_san('Bxc3')
            assert board.is_stalemate()

            # Read the guard and piece counts back from the sample finish.
            squares = range(24, 64)
            pieces = [board.remove_piece_at(s) for s in squares if board.piece_at(s)]
            bishops = [v for v in pieces if v.piece_type == chess.BISHOP]
            rest = [v for v in pieces if v.piece_type != chess.BISHOP]
            assert len(bishops) == 2 and len(rest) == 11
            guard = board.piece_at(chess.B2).symbol()
            group = guard, ''.join(sorted(v.symbol() for v in rest))
            assert group not in groups
            groups.add(group)

            distinct = factorial(38) // factorial(27)
            for count in Counter(rest).values():
                distinct //= factorial(count)
            subtotal[guard] += 20**2 * distinct

            for _ in range(20):
                test = board.copy(stack=False)
                for i, piece in enumerate(bishops):
                    colour = [s for s in squares if (s//8 + s%8) % 2 == i]
                    test.set_piece_at(rng.choice(colour), piece)
                empty = [s for s in squares if not test.piece_at(s)]
                for s, piece in zip(rng.sample(empty, len(rest)), rest):
                    test.set_piece_at(s, piece)
                assert test.is_valid() and test.is_stalemate()
                tested += 1
    print(f'{len(groups)} families, {tested} sampled stalemates')
    total = sum(subtotal.values()) + 7224
    print(f"Rook {subtotal['R']}, knight {subtotal['N']}, including kings {total}")
    statement = Path('ChessSolve/Drawn.lean').read_text()
    assert total == int(re.search(r'∃ g : Fin (\d+)', statement)[1])


if __name__ == '__main__':
    sample()
