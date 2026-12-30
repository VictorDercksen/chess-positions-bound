"""Enumerate K=2 independently. Print White square, Black square and turn."""
from collections import deque
from itertools import permutations, product
import sys


def adjacent(a, b):
    return max(abs(a[0] - b[0]), abs(a[1] - b[1])) == 1


def name(square):
    return "abcdefgh"[square[0]] + str(square[1] + 1)


def main():
    squares = list(product(range(8), repeat=2))
    moves = {a: [b for b in squares if adjacent(a, b)] for a in squares}
    legal = {(w, b, t) for w, b in permutations(squares, 2)
             if b not in moves[w] for t in range(2)}
    # Find a quiet predecessor for each placement by playing backwards.
    # The starting position here is the end of the game given in work/C9.md.
    seed = ((4, 0), (5, 3), 0)
    seen = {seed}
    todo = deque([seed])
    while todo:
        w, b, turn = todo.popleft()
        for source in moves[b if turn == 0 else w]:
            prev = (w, source, 1) if turn == 0 else (source, b, 0)
            if prev in legal and prev not in seen:
                seen.add(prev)
                todo.append(prev)
    if seen != legal:
        raise SystemExit(f"Reverse search missed {len(legal - seen)} positions")
    # Verify the forward direction independently of reversal or turn symmetry.
    reached = {seed}
    todo.append(seed)
    while todo:
        w, b, turn = todo.popleft()
        for dest in moves[w if turn == 0 else b]:
            nxt = (dest, b, 1) if turn == 0 else (w, dest, 0)
            if nxt in legal and nxt not in reached:
                reached.add(nxt)
                todo.append(nxt)
    if reached != legal:
        raise SystemExit(f"Forward search missed {len(legal - reached)} positions")
    for w, b, turn in sorted(reached):
        print(name(w), name(b), "wb"[turn])
    print(f"K=2 N={len(reached)}", file=sys.stderr)


if __name__ == "__main__":
    main()
