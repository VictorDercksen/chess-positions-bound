"""Check the Layout mask stream against the material-first backward search."""
from collections import Counter
import sys

from compare_four import read
from reconcile import KINDS


def verify(report, rights, lines):
    depth, data = read(report, 0)
    if depth != "3" or rights not in (0, 1):
        raise ValueError("Use a depth-three table and zero or one right")
    rows = 0
    previous = None
    count = Counter()
    for line in lines:
        turn, flags, s, d, a, b, *words = map(int, line.split())
        key = flags, s, d, a, b, turn
        if previous is not None and key <= previous:
            raise ValueError("Keys must increase strictly")
        previous = key
        if (flags not in range(16) or flags.bit_count() != rights or not 0 <= s < d < 64
                or min(a, b) < 0 or max(a, b) >= 10 or turn not in (0, 1)):
            raise ValueError(f"Bad row {key}")
        if len(words) != 64 or not any(words) or any(w < 0 or w >= 2**64 for w in words):
            raise ValueError("Bad king mask")
        if words[s] or words[d] or any(w & (1 << s | 1 << d | 1 << y)
                                       for y, w in enumerate(words)):
            raise ValueError("Overlapping men")
        if flags:
            j = flags.bit_length()-1
            c = j//2
            rook = (7, 0, 63, 56)[j]
            home = 4+56*c
            if (rook, 5*c+3) not in ((s, a), (d, b)):
                raise ValueError("Missing home rook")
            if turn == c:
                if any(w & ~(1 << home) for w in words):
                    raise ValueError("Wrong home king on move")
            elif a//5 != c or b//5 != c or any(w for y, w in enumerate(words) if y != home):
                raise ValueError("Impossible last mover with a right")
        count[KINDS[min(a, b)]+KINDS[max(a, b)]] += sum(w.bit_count() for w in words)
        rows += 1
    expected = {m: v[1] for (m, f), v in data.items() if f == str(rights) and m != "sum"}
    if count != expected:
        raise ValueError(f"Different material totals: {count} versus {expected}")
    print(f"Rights {rights}: {rows} distinct rows, {sum(count.values())} candidate king pairs")


if __name__ == "__main__":
    verify(sys.argv[1], int(sys.argv[2]), sys.stdin)
