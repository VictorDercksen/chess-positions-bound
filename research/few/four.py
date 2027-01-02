"""Replay the openings before starting the forward four-man search."""
from itertools import combinations
from pathlib import Path
import argparse
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "v4" / "games"))
import rules_own as rules


def replay(line, knight=False):
    a, b, w, k, t, *moves = map(int, line.split())
    extra = ()
    if knight:
        color, square, *moves = moves
        extra = (color, square)
    p = rules.initial()
    for i, move in enumerate(moves, 1):
        p = rules.legal(p, *divmod(move, 64))
        if p is None:
            raise ValueError(f"Illegal move for {a}, {b} at ply {i}")
    board = [None]*64
    board[w], board[k] = (0, "K"), (1, "K")
    for s in a, b:
        board[s] = (int(s >= 48), "P")
    if knight:
        board[square] = (color, "N")
    if p.b != board or p.t != t or any(p.cr) or p.ep is not None:
        raise ValueError(f"Wrong end position for {a}, {b}")
    return a, b, w, k, t, *extra


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("depth", type=int, nargs="?", default=3)
    parser.add_argument("--captures", action="store_true")
    parser.add_argument("--promote", action="store_true")
    parser.add_argument("--pawn-gaps", action="store_true", help="include captures and list missing pawn pairs on stderr")
    args = parser.parse_args()
    starts = list(map(replay, (HERE / "home.txt").read_text().splitlines()))
    home = [*range(8, 16), *range(48, 56)]
    if [s[:2] for s in starts] != list(combinations(home, 2)):
        raise ValueError("Expected each home pair once in order")
    if args.captures or args.pawn_gaps or args.promote:
        knights = [replay(line, True) for line in (HERE / "knights.txt").read_text().splitlines()]
        keys = [(a, b, c) for a, b in combinations(home, 2)
                for c in sorted({int(a < 48), int(b < 48)})]
        if [(s[0], s[1], s[5]) for s in knights] != keys:
            raise ValueError("Expected 184 pawn-pair and knight seeds")
        starts.extend(knights)
    data = "".join(" ".join(map(str, s))+"\n" for s in starts)
    with tempfile.TemporaryDirectory() as td:
        exe = Path(td) / "four"
        subprocess.run(["g++", "-O3", "-std=c++17", "-fopenmp", "-Wall", "-Wextra",
                        str(HERE / "four.cpp"), "-o", str(exe)], check=True)
        mode = "--captures" if args.captures else "--forward"
        if args.promote:
            mode = "--promote"
        if args.pawn_gaps:
            mode = "--pawn-gaps"
        subprocess.run([str(exe), str(args.depth), mode], input=data, text=True, check=True)


if __name__ == "__main__":
    main()
