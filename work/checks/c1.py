"""Checks one batch of the one-pawn count.  usage: python3 work/checks/c1.py BATCH [RERUN]

BATCH is a number. The batch covers 100 lines of research/v3/order.txt, batch 1 starts at line 2535.
Without RERUN: every part of the batch is there exactly once, and nothing else.
With RERUN, an output file of cntall made by somebody else: its parts agree with the batch to 12 digits.
"""
import sys


def read(path):
    parts = {}
    for line in open(path):
        w = line.split()
        if not w:
            continue
        if w[-1] != "E" or "value" not in w:
            sys.exit(f"{path}: unfinished line: {line.strip()[:80]}")
        key = (w[0], w[1])
        if key in parts:
            sys.exit(f"{path}: part {key} appears twice")
        parts[key] = float(w[w.index("value") + 1])
    return parts


n = int(sys.argv[1])
order = [tuple(line.split()[:2]) for line in open("research/v3/order.txt") if line.strip()]
first = 2534 + 100 * (n - 1)
want = order[first:first + 100]
if n < 1 or not want:
    sys.exit(f"there is no batch {n}")
got = read(f"research/v3/batches/{n:03d}.txt")
if set(got) != set(want):
    sys.exit(f"{len(set(want) - set(got))} parts missing, {len(set(got) - set(want))} parts too many")
if min(got.values()) < 0:
    sys.exit("negative value")
print(f"batch {n}: {len(got)} parts, 8 * sum = {8 * sum(got.values()):.6e}")
if len(sys.argv) > 2:
    again = read(sys.argv[2])
    if not again or not set(again) <= set(want):
        sys.exit("the rerun holds no part, or parts of another batch")
    for key, value in again.items():
        if abs(value - got[key]) > 1e-12 * abs(got[key]):
            sys.exit(f"part {key}: {got[key]!r} in the batch, {value!r} in the rerun")
    print(f"rerun: {len(again)} parts agree")
