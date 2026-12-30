"""Separate verifier comparing decoded 5x5 policy moves against reference moves."""

from typing import Dict, List, Tuple

Key = Tuple[str, str]
Move = Tuple[int, int, int]


class VerificationError(Exception):
    """Raised with a specific reason when decoded output does not match reference."""

    def __init__(self, kind: str, message: str) -> None:
        super().__init__(f"{kind}: {message}")
        self.kind = kind


def parse_policy_file(path: str) -> List[Tuple[Key, Move]]:
    rows: List[Tuple[Key, Move]] = []
    with open(path, "r", encoding="ascii") as f:
        for lineno, line in enumerate(f, 1):
            parts = line.split()
            if not parts:
                continue
            if len(parts) != 5:
                raise VerificationError("malformed_line", f"line {lineno}: expected 5 fields")
            key = (parts[0], parts[1])
            mv = (int(parts[2]), int(parts[3]), int(parts[4]))
            rows.append((key, mv))
    return rows


def verify_decoded(reference: Dict[Key, Move], decoded_path: str) -> int:
    """Verify exact replay of every key and move triple.

    Rejects duplicate keys, missing keys, extra keys, and changed move triples.
    """
    rows = parse_policy_file(decoded_path)
    seen: Dict[Key, Move] = {}
    for key, mv in rows:
        if key in seen:
            raise VerificationError("duplicate_key", f"duplicate key {key[0]} {key[1]}")
        seen[key] = mv

    missing = set(reference) - set(seen)
    if missing:
        ex = min(missing)
        raise VerificationError(
            "missing_key",
            f"{len(missing)} missing key(s), first: {ex[0]} {ex[1]}",
        )

    extra = set(seen) - set(reference)
    if extra:
        ex = min(extra)
        raise VerificationError(
            "extra_key",
            f"{len(extra)} unexpected key(s), first: {ex[0]} {ex[1]}",
        )

    for key, ref_mv in reference.items():
        got_mv = seen[key]
        if got_mv != ref_mv:
            raise VerificationError(
                "changed_move",
                f"key {key[0]} {key[1]}: expected {ref_mv}, got {got_mv}",
            )

    return len(seen)
