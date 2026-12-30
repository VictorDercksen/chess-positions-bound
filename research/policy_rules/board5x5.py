"""Gardner 5x5 chess board representation and legal move generator.

Follows the rules documented in research/solve/mini/README.md and
research/solve/mini/check.cpp:
- 5x5 board, squares 0 = a1, 1 = b1, ..., 5 = a2, ..., 24 = e5.
- No double pawn step, no castling, no en passant.
- Promotions: 0 = none, 1 = N, 2 = B, 3 = R, 4 = Q.
- Canonical left-right mirror key for symmetric lookups.
"""

from typing import List, Sequence, Tuple

KD = ((1, 0), (1, 1), (0, 1), (-1, 1), (-1, 0), (-1, -1), (0, -1), (1, -1))
ND = ((1, 2), (2, 1), (2, -1), (1, -2), (-1, -2), (-2, -1), (-2, 1), (-1, 2))

KING_ADJ: Tuple[Tuple[int, ...], ...] = tuple(
    tuple(
        5 * (s // 5 + dy) + (s % 5 + dx)
        for dx, dy in KD
        if 0 <= s % 5 + dx < 5 and 0 <= s // 5 + dy < 5
    )
    for s in range(25)
)
KNIGHT_ADJ: Tuple[Tuple[int, ...], ...] = tuple(
    tuple(
        5 * (s // 5 + dy) + (s % 5 + dx)
        for dx, dy in ND
        if 0 <= s % 5 + dx < 5 and 0 <= s // 5 + dy < 5
    )
    for s in range(25)
)
_RAYS = tuple(
    tuple(
        tuple(
            5 * (s // 5 + k * dy) + (s % 5 + k * dx)
            for k in range(1, 5)
            if 0 <= s % 5 + k * dx < 5 and 0 <= s // 5 + k * dy < 5
        )
        for dx, dy in KD
    )
    for s in range(25)
)
ORTH_RAYS: Tuple[Tuple[Tuple[int, ...], ...], ...] = tuple(
    tuple(r for i, r in enumerate(_RAYS[s]) if not (i & 1) and r)
    for s in range(25)
)
DIAG_RAYS: Tuple[Tuple[Tuple[int, ...], ...], ...] = tuple(
    tuple(r for i, r in enumerate(_RAYS[s]) if (i & 1) and r)
    for s in range(25)
)
ALL_RAYS: Tuple[Tuple[Tuple[int, ...], ...], ...] = tuple(
    tuple(r for r in _RAYS[s] if r)
    for s in range(25)
)

# Integer piece encoding:
# 0 = empty, 1..6 = White (P, N, B, R, Q, K), 7..12 = Black (p, n, b, r, q, k)
CH2INT = {
    ".": 0,
    "P": 1, "N": 2, "B": 3, "R": 4, "Q": 5, "K": 6,
    "p": 7, "n": 8, "b": 9, "r": 10, "q": 11, "k": 12,
}

# Canonical piece ordering observed on terminal choices: N < B < R < Q < K < P
PORD_W = (9, 5, 0, 1, 2, 3, 4)
# Capture target values (p=1, n=3, b=3, r=5, q=9)
CAPVAL = (0, 0, 0, 0, 0, 0, 0, 1, 3, 3, 5, 9, 0)
MIRROR = tuple(y * 5 + 4 - x for y in range(5) for x in range(5))

Move = Tuple[int, int, int]


def parse_fen(fen: str) -> List[int]:
    """Parse a 5x5 FEN placement string into a length-25 integer board."""
    b = [0] * 25
    y, x = 4, 0
    for ch in fen:
        if ch == "/":
            y -= 1
            x = 0
        elif "1" <= ch <= "5":
            x += ord(ch) - 48
        else:
            b[5 * y + x] = CH2INT[ch]
            x += 1
    return b


def mirror_key(b: Sequence[int]) -> bytes:
    """Return the canonical 25-byte key under left-right reflection."""
    s1 = bytes(b)
    s2 = bytes(b[i] for i in MIRROR)
    return s1 if s1 <= s2 else s2


def in_check_w(b: Sequence[int]) -> bool:
    """Return True if the White king is attacked by any Black piece."""
    ks = b.index(6)
    for t in KNIGHT_ADJ[ks]:
        if b[t] == 8:
            return True
    kx, ky = ks % 5, ks // 5
    if ky < 4:
        base = ks + 5
        if kx > 0 and b[base - 1] == 7:
            return True
        if kx < 4 and b[base + 1] == 7:
            return True
    for t in KING_ADJ[ks]:
        if b[t] == 12:
            return True
    for ray in ORTH_RAYS[ks]:
        for t in ray:
            c = b[t]
            if c:
                if c == 10 or c == 11:
                    return True
                break
    for ray in DIAG_RAYS[ks]:
        for t in ray:
            c = b[t]
            if c:
                if c == 9 or c == 11:
                    return True
                break
    return False


def in_check_b(b: Sequence[int]) -> bool:
    """Return True if the Black king is attacked by any White piece."""
    ks = b.index(12)
    for t in KNIGHT_ADJ[ks]:
        if b[t] == 2:
            return True
    kx, ky = ks % 5, ks // 5
    if ky > 0:
        base = ks - 5
        if kx > 0 and b[base - 1] == 1:
            return True
        if kx < 4 and b[base + 1] == 1:
            return True
    for t in KING_ADJ[ks]:
        if b[t] == 6:
            return True
    for ray in ORTH_RAYS[ks]:
        for t in ray:
            c = b[t]
            if c:
                if c == 4 or c == 5:
                    return True
                break
    for ray in DIAG_RAYS[ks]:
        for t in ray:
            c = b[t]
            if c:
                if c == 3 or c == 5:
                    return True
                break
    return False


def legal_moves_w_canonical(b: List[int]) -> List[Move]:
    """Generate White's legal moves in canonical order.

    Order: piece type N < B < R < Q < K < P, then from-square ascending,
    to-square ascending, promotion descending (Q, R, B, N).
    """
    res: List[Move] = []
    by_p: Tuple[List[Tuple[int, int]], ...] = ([], [], [], [], [], [])
    for s in range(25):
        c = b[s]
        if 1 <= c <= 6:
            by_p[PORD_W[c]].append((s, c))
    for grp in by_p:
        for s, c in grp:
            cands: List[Tuple[int, int]] = []
            if c == 2:
                for t in KNIGHT_ADJ[s]:
                    if not (1 <= b[t] <= 6):
                        cands.append((t, 0))
                cands.sort()
            elif c == 6:
                for t in KING_ADJ[s]:
                    if not (1 <= b[t] <= 6):
                        cands.append((t, 0))
                cands.sort()
            elif c == 3:
                for ray in DIAG_RAYS[s]:
                    for t in ray:
                        z = b[t]
                        if z == 0:
                            cands.append((t, 0))
                        else:
                            if z >= 7:
                                cands.append((t, 0))
                            break
                cands.sort()
            elif c == 4:
                for ray in ORTH_RAYS[s]:
                    for t in ray:
                        z = b[t]
                        if z == 0:
                            cands.append((t, 0))
                        else:
                            if z >= 7:
                                cands.append((t, 0))
                            break
                cands.sort()
            elif c == 5:
                for ray in ALL_RAYS[s]:
                    for t in ray:
                        z = b[t]
                        if z == 0:
                            cands.append((t, 0))
                        else:
                            if z >= 7:
                                cands.append((t, 0))
                            break
                cands.sort()
            else:  # White pawn
                x, y = s % 5, s // 5
                if y < 4:
                    t = s + 5
                    if x > 0 and b[t - 1] >= 7:
                        if y == 3:
                            cands.extend(((t - 1, 4), (t - 1, 3), (t - 1, 2), (t - 1, 1)))
                        else:
                            cands.append((t - 1, 0))
                    if b[t] == 0:
                        if y == 3:
                            cands.extend(((t, 4), (t, 3), (t, 2), (t, 1)))
                        else:
                            cands.append((t, 0))
                    if x < 4 and b[t + 1] >= 7:
                        if y == 3:
                            cands.extend(((t + 1, 4), (t + 1, 3), (t + 1, 2), (t + 1, 1)))
                        else:
                            cands.append((t + 1, 0))
            for to, pr in cands:
                old_t = b[to]
                b[s] = 0
                b[to] = (pr + 1) if pr else c
                if not in_check_w(b):
                    res.append((s, to, pr))
                b[s] = c
                b[to] = old_t
    return res


def has_any_legal_b(b: List[int]) -> bool:
    """Return True as soon as any legal Black reply is found."""
    for s in range(25):
        c = b[s]
        if c < 7:
            continue
        cands: List[Tuple[int, int]] = []
        if c == 7:
            x, y = s % 5, s // 5
            if y > 0:
                t = s - 5
                pr = 4 if y == 1 else 0
                if b[t] == 0:
                    cands.append((t, pr))
                if x > 0 and 1 <= b[t - 1] <= 6:
                    cands.append((t - 1, pr))
                if x < 4 and 1 <= b[t + 1] <= 6:
                    cands.append((t + 1, pr))
        elif c == 8:
            for t in KNIGHT_ADJ[s]:
                if b[t] < 7:
                    cands.append((t, 0))
        elif c == 12:
            for t in KING_ADJ[s]:
                if b[t] < 7:
                    cands.append((t, 0))
        elif c == 9:
            for ray in DIAG_RAYS[s]:
                for t in ray:
                    z = b[t]
                    if z == 0:
                        cands.append((t, 0))
                    else:
                        if z <= 6:
                            cands.append((t, 0))
                        break
        elif c == 10:
            for ray in ORTH_RAYS[s]:
                for t in ray:
                    z = b[t]
                    if z == 0:
                        cands.append((t, 0))
                    else:
                        if z <= 6:
                            cands.append((t, 0))
                        break
        else:  # Black queen
            for ray in ALL_RAYS[s]:
                for t in ray:
                    z = b[t]
                    if z == 0:
                        cands.append((t, 0))
                    else:
                        if z <= 6:
                            cands.append((t, 0))
                        break
        for to, pr in cands:
            old_t = b[to]
            b[s] = 0
            b[to] = (pr + 7) if pr else c
            ok = not in_check_b(b)
            b[s] = c
            b[to] = old_t
            if ok:
                return True
    return False


def black_reply_closure(b: List[int], key_set: set, men: int) -> Tuple[bool, bool, bool]:
    """Evaluate Black replies after a White move.

    Returns (has_reply, all_in_key_set, all_in_key_set_or_le5).
    Short-circuits once has_reply is True and neither closure condition can hold,
    or immediately on the first legal reply when men <= 5 (where table closure
    already holds for the parent position).
    """
    if men <= 5:
        has_rep = has_any_legal_b(b)
        return has_rep, False, True
    has_rep = False
    all_in = True
    all_tb = True
    for s in range(25):
        c = b[s]
        if c < 7:
            continue
        cands: List[Tuple[int, int]] = []
        if c == 7:
            x, y = s % 5, s // 5
            if y > 0:
                t = s - 5
                if b[t] == 0:
                    if y == 1:
                        cands.extend(((t, 4), (t, 3), (t, 2), (t, 1)))
                    else:
                        cands.append((t, 0))
                if x > 0 and 1 <= b[t - 1] <= 6:
                    if y == 1:
                        cands.extend(((t - 1, 4), (t - 1, 3), (t - 1, 2), (t - 1, 1)))
                    else:
                        cands.append((t - 1, 0))
                if x < 4 and 1 <= b[t + 1] <= 6:
                    if y == 1:
                        cands.extend(((t + 1, 4), (t + 1, 3), (t + 1, 2), (t + 1, 1)))
                    else:
                        cands.append((t + 1, 0))
        elif c == 8:
            for t in KNIGHT_ADJ[s]:
                if b[t] < 7:
                    cands.append((t, 0))
        elif c == 12:
            for t in KING_ADJ[s]:
                if b[t] < 7:
                    cands.append((t, 0))
        elif c == 9:
            for ray in DIAG_RAYS[s]:
                for t in ray:
                    z = b[t]
                    if z == 0:
                        cands.append((t, 0))
                    else:
                        if z <= 6:
                            cands.append((t, 0))
                        break
        elif c == 10:
            for ray in ORTH_RAYS[s]:
                for t in ray:
                    z = b[t]
                    if z == 0:
                        cands.append((t, 0))
                    else:
                        if z <= 6:
                            cands.append((t, 0))
                        break
        else:
            for ray in ALL_RAYS[s]:
                for t in ray:
                    z = b[t]
                    if z == 0:
                        cands.append((t, 0))
                    else:
                        if z <= 6:
                            cands.append((t, 0))
                        break
        for to, pr in cands:
            old_t = b[to]
            b[s] = 0
            b[to] = (pr + 7) if pr else c
            if not in_check_b(b):
                has_rep = True
                if all_in or all_tb:
                    if mirror_key(b) not in key_set:
                        all_in = False
                        if men - (1 if old_t else 0) > 5:
                            all_tb = False
                if not all_tb:
                    b[s] = c
                    b[to] = old_t
                    return True, False, False
            b[s] = c
            b[to] = old_t
    return has_rep, all_in, all_tb


def encode_exceptions(indices: Sequence[int], ranks: Sequence[int]) -> bytes:
    """Encode (sorted state indices, legal-move ranks) via delta varints."""
    import struct
    deltas = bytearray()
    prev = 0
    for idx in indices:
        d = idx - prev
        prev = idx
        while d >= 0x80:
            deltas.append((d & 0x7F) | 0x80)
            d >>= 7
        deltas.append(d)
    return struct.pack("<I", len(indices)) + bytes(deltas) + bytes(ranks)


def decode_exceptions(data: bytes) -> dict:
    """Decode delta-varint exception map {state_index: legal_move_rank}."""
    import struct
    count = struct.unpack_from("<I", data, 0)[0]
    pos = 4
    indices: List[int] = []
    prev = 0
    for _ in range(count):
        shift = 0
        val = 0
        while True:
            byte = data[pos]
            pos += 1
            val |= (byte & 0x7F) << shift
            if not (byte & 0x80):
                break
            shift += 7
        prev += val
        indices.append(prev)
    ranks = data[pos : pos + count]
    if len(ranks) != count or pos + count != len(data):
        raise ValueError("Corrupt exception payload length")
    return dict(zip(indices, ranks))
