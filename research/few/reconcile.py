"""Require a replay from the initial position for every remaining gap.

The three input files are the backward table, the --promote table and its
stderr. Run rights.py as well to check the castling rows.
"""
from collections import Counter
from pathlib import Path
import sys

import close_pawns
from compare_four import compare, read
from four import HERE, rules

KINDS = "PNBRQpnbrq"


def pawn_games():
    for line in (HERE / "pawn_paths.txt").read_text().splitlines():
        c, p, d, q, w, k, t = close_pawns.replay(line)
        yield 5*c, p, 5*d, q, w, k, t


def play(game, moves):
    for move in moves:
        kind, code = divmod(move, 4096)
        if kind not in range(5):
            raise ValueError(f"Invalid promotion {kind}")
        game = rules.legal(game, *divmod(code, 64), KINDS[kind] if kind else None)
        if game is None:
            raise ValueError(f"Illegal move {move}")
    return game


def paths(starts, finishes):
    # rules_own.legal copies the board, so branches may share a prefix.
    roots = [play(rules.initial(), map(int, line.split())) for line in starts.splitlines()]
    used = set()
    for line in finishes.splitlines():
        a, p, b, q, w, k, t, i, *moves = map(int, line.split())
        if i not in range(len(roots)) or not moves:
            raise ValueError("Invalid opening or empty continuation")
        used.add(i)
        game = play(roots[i], moves)
        board = [None]*64
        board[w], board[k] = (0, "K"), (1, "K")
        for kind, square in ((a, p), (b, q)):
            board[square] = (kind//5, KINDS[kind%5])
        if (game.b, game.t, game.ep) != (board, t, None) or any(game.cr):
            raise ValueError(f"Wrong endpoint for {line[:24]}")
        yield a, p, b, q, w, k, t
    if len(used) != len(roots):
        raise ValueError("Unused opening")


def gaps(rows, diagnostic):
    missing = [tuple(map(int, line.split()[1:])) for line in diagnostic.splitlines()
               if line.startswith("rest ")]
    by_pair = Counter(KINDS[a]+KINDS[b] for a, p, b, q, w, k, t in missing)
    if len(set(missing)) != len(missing):
        raise ValueError("Duplicate missing position")
    for (men, field), row in rows.items():
        if field == "0" and men != "sum" and by_pair[men] != row[-1]:
            raise ValueError(f"Gap count differs for {men}")
    if len(missing) != rows["sum", "0"][-1]:
        raise ValueError("Unexpected missing keys")
    return sorted(missing)


def reconcile(backward, forward, diagnostic):
    compare(backward, forward)
    depth, rows = read(forward, 2)
    if int(depth) < 3:
        raise ValueError("Expected at least three plies")
    missing = gaps(rows, diagnostic)
    games = list(pawn_games())
    extra = list(paths((HERE / "starts.txt").read_text(), (HERE / "finish.txt").read_text()))
    if sorted(games + extra) != missing:
        raise ValueError("Expected exactly one game per missing key")
    total = rows["sum", "0"][4] + len(missing)
    print(f"No rights or target: {len(games)} pawn games and {len(extra)} other games")
    print(f"All {total} no-right, no-target candidates covered")
    if [rows["sum", field][1] for field in "12E"] != [159716, 78, 84732]:
        raise ValueError("Different castling or target counts")
    print("Cumulative search count including M2, rights and targets:",
          3895474 + rows["sum", "all"][1])


if __name__ == "__main__":
    reconcile(sys.argv[1], sys.argv[2], Path(sys.argv[3]).read_text())
