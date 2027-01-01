"""Replay two-capture games and check that they fill exactly the missing pawn keys."""
from pathlib import Path
import sys

from compare_four import read
from four import HERE, rules


def replay(line):
    a, p, b, q, w, k, t, *moves = map(int, line.split())
    game = rules.initial()
    for i, move in enumerate(moves, 1):
        game = rules.legal(game, *divmod(move, 64))
        if game is None:
            raise ValueError(f"Illegal move at ply {i}")
    board = [None]*64
    board[p], board[q] = (a, "P"), (b, "P")
    board[w], board[k] = (0, "K"), (1, "K")
    if (game.b, game.t, game.ep) != (board, t, None) or any(game.cr):
        raise ValueError("Endpoint disagrees with game")
    return a, p, b, q, w, k, t


def check(report, diagnostic, games):
    depth, rows = read(report, 2)
    if int(depth) < 3:
        raise ValueError("Use at least three plies of backward search")
    gaps = [tuple(map(int, line.split()[1:])) for line in diagnostic.splitlines()
            if line.startswith("gap ")]
    witnesses = [replay(line) for line in games.splitlines()]
    if len(gaps) != len(set(gaps)) or sorted(witnesses) != sorted(gaps):
        raise ValueError("Expected exactly one game per missing key")
    total = 0
    for a, b in [(0, 0), (0, 1), (1, 1)]:
        label = "Pp"[a]+"Pp"[b]
        row = rows[label, "0"]
        count = sum((z[0], z[2]) == (a, b) for z in witnesses)
        if count != row[-1]:
            raise ValueError(f"Wrong number of entries for {label}")
        total += row[1]
        print(label, row[-2], "+", count, "=", row[1])
    print("Two pawns without a target, search only:", total)


if __name__ == "__main__":
    check(sys.argv[1], Path(sys.argv[2]).read_text(), (HERE / "pawn_paths.txt").read_text())
