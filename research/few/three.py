"""List the K <= 3 candidates, replaying the four-man seeds before search.

Run from the repository root. The C++ code takes only replayed seed positions.
Squares in seeds.txt use a1=0. Each move is 64*source+destination, with no
promotions. The first six columns are owner, pawn/rook square, owner's king,
other king, knight and turn. Colours are 0 for White and 1 for Black.
"""
import argparse
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "v4" / "games"))
import rules_own as rules


def replay(line):
    owner, p, w, b, n, turn, *moves = map(int, line.split())
    pos = rules.initial()
    for ply, move in enumerate(moves, 1):
        pos = rules.legal(pos, *divmod(move, 64))
        if pos is None:
            raise ValueError(f"Illegal seed move at ply {ply}")
    rook = p in (0, 7, 56, 63)
    board = [None] * 64
    board[w], board[b] = (owner, "K"), (1 - owner, "K")
    board[p] = (owner, "R" if rook else "P")
    board[n] = (owner if rook else 1 - owner, "N")
    rights = tuple(rook and p == s for s in (7, 0, 63, 56))
    if (pos.b, pos.t, pos.cr, pos.ep) != (board, turn, rights, None):
        raise ValueError(f"Seed mismatch for owner {owner} on square {p}")
    return f"{owner} {p} {w} {b} {n} {turn}\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rejected", action="store_true",
                        help="list only static candidates excluded by the retrograde test")
    args = parser.parse_args()
    rows = (HERE / "seeds.txt").read_text().splitlines()
    seeds = "".join(map(replay, rows))
    if len(rows) != 20:
        raise ValueError("Expected 20 games")
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp) / "three"
        subprocess.run(["g++", "-O3", "-std=c++17", "-Wall", "-Wextra",
                        str(HERE / "three.cpp"), "-o", str(exe)], check=True)
        kings = subprocess.check_output([sys.executable, str(HERE / "kings.py")], text=True)
        if not args.rejected:
            for row in kings.splitlines():
                print(row, "- -")
        sys.stdout.flush()
        mode = "rejected" if args.rejected else "accepted"
        subprocess.run([str(exe), str(len(kings.splitlines())), mode],
                       input=seeds, check=True, text=True)


if __name__ == "__main__":
    main()
