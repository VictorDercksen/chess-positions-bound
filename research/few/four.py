"""Replay all 120 openings before starting the forward four-man search."""
from itertools import combinations
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "v4" / "games"))
import rules_own as rules


def replay(line):
    a, b, w, k, t, *moves = map(int, line.split())
    p = rules.initial()
    for i, move in enumerate(moves, 1):
        p = rules.legal(p, *divmod(move, 64))
        if p is None:
            raise ValueError(f"Illegal move for {a}, {b} at ply {i}")
    board = [None]*64
    board[w], board[k] = (0, "K"), (1, "K")
    for s in a, b:
        board[s] = (int(s >= 48), "P")
    if p.b != board or p.t != t or any(p.cr) or p.ep is not None:
        raise ValueError(f"Wrong end position for {a}, {b}")
    return a, b, w, k, t


def main():
    starts = list(map(replay, (HERE / "home.txt").read_text().splitlines()))
    home = [*range(8, 16), *range(48, 56)]
    if [s[:2] for s in starts] != list(combinations(home, 2)):
        raise ValueError("Expected each home pair once in order")
    data = "".join(" ".join(map(str, s))+"\n" for s in starts)
    with tempfile.TemporaryDirectory() as td:
        exe = Path(td) / "four"
        subprocess.run(["g++", "-O3", "-std=c++17", "-fopenmp", "-Wall", "-Wextra",
                        str(HERE / "four.cpp"), "-o", str(exe)], check=True)
        depth = sys.argv[1] if len(sys.argv) > 1 else "3"
        subprocess.run([str(exe), depth, "--forward"], input=data, text=True, check=True)


if __name__ == "__main__":
    main()
