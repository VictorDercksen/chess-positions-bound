"""Compare two independent listings with the masks supplied to Lean.

This optional diagnostic reads the generated declarations as text. It is
separate from both the enumerator (three.py) and the proof generator.
"""

import argparse
import re
from collections import defaultdict
from pathlib import Path

MODULES = Path(__file__).resolve().parents[2] / "ChessBound" / "Few"
SQUARES = [f + r for r in "12345678" for f in "abcdefgh"]
INDEX = {s: i for i, s in enumerate(SQUARES)}
PIECES = dict(rook="R", queen="Q", knight="N", bishop="B", pawn="P")
RIGHTS = {0: "Q", 7: "K", 56: "q", 63: "k"}


def read(pattern):
    return "\n".join(f.read_text() for f in sorted(MODULES.glob(pattern)))


def certificates():
    static = read("Static*.lean")
    layers = re.findall(
        r"def (\w+) : Layer := ⟨\.(\w+), \.(\w+), (\d+), (true|false)⟩", static)
    masks = {z: int(h, 16) for z, h in re.findall(r"def (\w+[UV]) : Nat := (\w+)", static)}
    moves = {}
    for name, label, up, down in re.findall(
            r"theorem (reach\w+) : Side (\w+) false (\w+) ∧\s+Side \2 true (\w+)",
            read("Moves*.lean")):
        moves[name] = label, int(up, 16), int(down, 16)
    # With a surviving right, only the owner can be about to move.
    for name, label, up in re.findall(
            r"theorem (\w+Start) : Side (\w+) false (\w+)", read("Roots*.lean")):
        moves[name] = label, int(up, 16), 0

    final = {}
    for label, n, first, second in re.findall(
            r"theorem (\w+)Done : Done \1 (\d+) :=\s+finish \1S (\w+)(?:\.1)? (.*)",
            read("Count*.lean")):
        src, up, down = moves[first]
        paired = second == first + ".2" or (second == f"(nilSide {label} true)" and down == 0)
        if not paired or label != src or up.bit_count() + down.bit_count() != int(n):
            raise ValueError(f"Inconsistent masks for {label}")
        final[label] = up, down
    if len(layers) != 612 or len(final) != 612:
        raise ValueError("Expected 612 layers")

    expected = {}
    for label, colour, kind, square, right in layers:
        index = int(square)
        flag = RIGHTS[index] if right == "true" else "-"
        letter = PIECES[kind]
        man = (letter if colour == "white" else letter.lower()) + SQUARES[index]
        turns = "wb" if colour == "white" else "bw"
        for turn, suffix, mask in zip(turns, "UV", final[label]):
            allowed = masks[label + suffix]
            key = man, flag, turn
            if mask & ~allowed or key in expected:
                raise ValueError(f"Unexpected mask for {key}")
            expected[key] = mask, allowed ^ mask
    return expected


def compare(path, expected, rejected):
    seen = defaultdict(int)
    bare = set()
    rows = 0
    with path.open() as stream:
        for line in stream:
            w, b, turn, man, flag = line.split()
            rows += 1
            if man == "-":
                if flag != "-":
                    raise ValueError("Castling right without a rook")
                bare.add((w, b, turn))
                continue
            owner, defender = (w, b) if man[0].isupper() else (b, w)
            seen[man, flag, turn] |= 1 << (64 * INDEX[defender] + INDEX[owner])

    kings = set() if rejected else {
        (w, b, t) for w, x in INDEX.items() for b, y in INDEX.items() for t in "wb"
        if max(abs(x % 8 - y % 8), abs(x // 8 - y // 8)) > 1
    }
    if bare != kings:
        raise ValueError(f"{path} has incorrect bare king placements")
    size = len(bare)
    for key, pair in expected.items():
        mask = pair[int(rejected)]
        diff = seen.pop(key, 0) ^ mask
        if diff:
            b, w = divmod((diff & -diff).bit_length() - 1, 64)
            raise ValueError(f"Mismatch for {key} with kings {SQUARES[w]}, {SQUARES[b]} (owner first)")
        size += mask.bit_count()
    if seen or rows != size:
        raise ValueError(f"{path} contains extra or repeated positions")
    print(f"{path} matches all {size:,} distinct positions")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("positions", type=Path)
    parser.add_argument("rejected", type=Path)
    args = parser.parse_args()
    expected = certificates()
    compare(args.positions, expected, False)
    compare(args.rejected, expected, True)
