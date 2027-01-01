"""Separate check of c12.cpp and c13.cpp with the package `chess` (python-chess). Shares no code with them.

  python3 work/checks/rows.py ply N [home]
      breadth-first search from the initial position, N plies. Prints for each ply the number of new
      positions with 32 men and all pawns at home, with 31 men and all pawns at home, and with 32 men and
      one rook pawn away from home, by the square of that pawn (both colours together). With `home` only the
      first two, which allows more plies: 7 takes seconds, `12 home` five minutes and 4 GB.
  python3 work/checks/rows.py sample < OUTPUT
      OUTPUT comes from `c12 EVERY` or `c13 COLOUR WING 0 EVERY 1`. Compares each sampled position's legal
      moves that stay in its row with python-chess, castling rights and turn included.
"""
import sys
from collections import Counter
import chess

R2, R7 = chess.BB_RANK_2, chess.BB_RANK_7
count = chess.popcount


def row(b):
    """men, missing home pawns, white and black pawns that are away from home"""
    w, k = b.pieces_mask(chess.PAWN, True), b.pieces_mask(chess.PAWN, False)
    return count(b.occupied), count(R2 & ~w) + count(R7 & ~k), w & ~R2, k & ~R7


def name(b):
    men, miss, w, k = row(b)
    if miss == 0 and men in (31, 32):
        return f"{men} men, all home"
    if men == 32 and miss == 1:
        s = chess.lsb(w | k)
        if s % 8 in (0, 7):
            return chess.square_name(s)
    return None


def plies(n, home):
    key = lambda b: (b.board_fen(), b.turn, b.castling_rights, b.ep_square if b.has_pseudo_legal_en_passant() else None)
    start = chess.Board()
    seen, front = {key(start)}, [start]
    for d in range(1, n + 1):
        new, c = [], Counter()
        for b in front:
            for m in b.legal_moves:
                q = b.copy(stack=False)
                q.push(m)
                k = name(q)
                if k and not (home and len(k) == 2) and key(q) not in seen:
                    seen.add(key(q))
                    new.append(q)
                    c[k] += 1
        front = new
        print(d, dict(sorted(c.items())), flush=True)


def sample():
    short = lambda b: " ".join(b.fen().split()[:3])
    n = moves = castlings = 0
    for line in sys.stdin:
        if not line.startswith("S "):
            continue
        f = line[2:].strip().split("|")
        b = chess.Board(f[0] + " - 0 1")
        if b.status() != chess.STATUS_VALID:
            sys.exit(f"invalid: {f[0]}")
        r, want = row(b), set()
        for m in b.legal_moves:
            c = b.is_castling(m)
            b.push(m)
            if row(b) == r:
                want.add(short(b))
                castlings += c
            b.pop()
        if want != set(f[1:]):
            sys.exit(f"different: {f[0]} {want ^ set(f[1:])}")
        n, moves = n + 1, moves + len(want)
    print(f"{n} positions, {moves} moves inside the row, {castlings} castlings, all equal")


if __name__ == "__main__":
    plies(int(sys.argv[2]), "home" in sys.argv[3:]) if sys.argv[1] == "ply" else sample()
