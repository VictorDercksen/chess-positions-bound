"""Baseline policy: move dictionary + one uint16 index per state."""

import struct
from typing import Dict, List, Sequence, Tuple

Move = Tuple[int, int, int]
CODE_FILES = ("policy_baseline.py",)
RULE_NAMES: Tuple[str, ...] = ()


def encode(keys: Sequence[Tuple[str, str]], moves: Sequence[Move]) -> Tuple[bytes, Dict[str, int], int]:
    """Encode moves as a sorted move table plus one uint16 index per state."""
    uniq = sorted(set(moves))
    m2i = {m: i for i, m in enumerate(uniq)}
    header = struct.pack("<HI", len(uniq), len(moves))
    table = struct.pack(f"<{len(uniq) * 3}b", *(x for m in uniq for x in m))
    indices = struct.pack(f"<{len(moves)}H", *(m2i[m] for m in moves))
    return header + table + indices, {}, len(moves)


def decode(keys: Sequence[Tuple[str, str]], payload: bytes) -> Tuple[List[Move], Dict[str, int], int]:
    """Decode baseline move dictionary payload given only keys and payload."""
    n_uniq, n_states = struct.unpack_from("<HI", payload, 0)
    if n_states != len(keys):
        raise ValueError(f"State count mismatch: payload={n_states}, keys={len(keys)}")
    off = 6
    raw_tbl = struct.unpack_from(f"<{n_uniq * 3}b", payload, off)
    off += n_uniq * 3
    uniq = [(raw_tbl[3 * i], raw_tbl[3 * i + 1], raw_tbl[3 * i + 2]) for i in range(n_uniq)]
    idx = struct.unpack_from(f"<{n_states}H", payload, off)
    if off + 2 * n_states != len(payload):
        raise ValueError("Trailing bytes in baseline payload")
    return [uniq[i] for i in idx], {}, n_states
