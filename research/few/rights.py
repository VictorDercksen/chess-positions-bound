"""Check the castling seeds with rules_own and run the fixed-rook search."""
from pathlib import Path
import subprocess
import tempfile

from four import HERE, rules


def replay(line, six=False):
    c, r, q, k, n, t, *moves = map(int, line.split())
    if six:
        f, *moves = moves
    p = rules.initial()
    for i, m in enumerate(moves, 1):
        p = rules.legal(p, *divmod(m, 64))
        if p is None:
            raise ValueError(f"Illegal move at ply {i}")
    board = [None]*64
    board[4+56*c], board[r] = (c, "K"), (c, "R")
    board[k], board[n] = (1-c, "K"), (c, "N")
    if six:
        board[n], board[f] = (1-c, "N"), (c, "N")
    board[q] = (c, "R") if q in (7, 63) else (int(q >= 48), "P")
    flags = tuple(s in (r, q) for s in (7, 0, 63, 56))
    if (p.b, p.t, p.cr, p.ep) != (board, t, flags, None):
        raise ValueError(f"Wrong endpoint for {r} and {q}")
    return f"{c} {r} {q} {k} {n} {t}" + (f" {f}" if six else "") + "\n"


def endpoint(line):
    c, r, x, k, t, *moves = map(int, line.split())
    p = rules.initial()
    for i, m in enumerate(moves, 1):
        p = rules.legal(p, *divmod(m, 64))
        if p is None:
            raise ValueError(f"Illegal move at ply {i}")
    board = [None]*64
    board[4+56*c], board[r], board[k] = (c, "K"), (c, "R"), (1-c, "K")
    board[x%64] = (x//320, "PNBRQ"[x//64%5])
    flags = tuple(s == r for s in (7, 0, 63, 56))
    if (p.b, p.t, p.cr, p.ep) != (board, t, flags, None):
        raise ValueError(f"Wrong endpoint for {r}, {x}, {k}")
    return c, r, x, k, t


def verify(output, errors, paths):
    gaps = [tuple(map(int, line.split()[1:])) for line in errors.splitlines()]
    games = [endpoint(line) for line in paths.splitlines()]
    if len(set(gaps)) != len(gaps) or sorted(games) != sorted(gaps):
        raise ValueError("Games do not match the list of missing positions")
    counts = [0, 0, 0]
    for line in output.splitlines()[1:]:
        rights, c, r, possible, found, missing = map(int, line.split())
        if found+missing != possible or (rights == 2 and missing):
            raise ValueError(line)
        counts[rights] += possible
    if counts[1:] != [159716, 78]:
        raise ValueError("Right totals differ from the depth-three search")
    print(output, end="")
    print(f"Verified {len(games)} extra games, {sum(counts)} candidates covered")


if __name__ == "__main__":
    lines = (HERE / "rights.txt").read_text().splitlines()
    if len(lines) != 66:
        raise ValueError("Expected 66 openings")
    extra = (HERE / "rights_six.txt").read_text().splitlines()
    if len(extra) != 32:
        raise ValueError("Expected 32 six-man openings")
    data = ""
    for i, line in enumerate(lines, 1):
        data += replay(line)
        if i%33 in (17, 0):
            data += "".join(replay(x, True) for x in extra[:8])
            extra = extra[8:]
    with tempfile.TemporaryDirectory() as td:
        exe = Path(td) / "four"
        subprocess.run(["g++", "-O3", "-std=c++17", "-fopenmp", "-Wall", "-Wextra",
                        str(HERE / "four.cpp"), "-o", str(exe)], check=True)
        result = subprocess.run([str(exe), "--rights"], input=data, text=True,
                                capture_output=True, check=True)
        verify(result.stdout, result.stderr, (HERE / "rights_paths.txt").read_text())
