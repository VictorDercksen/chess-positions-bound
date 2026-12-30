"""Fresh-process policy decoder for S12.

Reads ONLY the common sorted keys file and a policy payload file.
Never opens or references the reference move file.
"""

import argparse
import json
import os
import resource
import sys
import time
from typing import List, Tuple

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
if SCRIPT_DIR not in sys.path:
    sys.path.insert(0, SCRIPT_DIR)

import policy_baseline
import policy_closure
import policy_local

POLICIES = {
    "baseline_dict": policy_baseline,
    "local_rules": policy_local,
    "closure_rules": policy_closure,
}


def load_keys(path: str) -> List[Tuple[str, str]]:
    keys: List[Tuple[str, str]] = []
    with open(path, "r", encoding="ascii") as f:
        for line in f:
            parts = line.split()
            if not parts:
                continue
            if len(parts) != 2:
                raise ValueError(f"Expected 'fen turn' key line, got: {line.strip()!r}")
            keys.append((parts[0], parts[1]))
    return keys


def main() -> None:
    parser = argparse.ArgumentParser(description="Decode a 5x5 policy from keys and payload.")
    parser.add_argument("--policy", required=True, choices=sorted(POLICIES))
    parser.add_argument("--keys", required=True, help="Sorted 'fen turn' keys file (no moves)")
    parser.add_argument("--payload", required=True, help="Binary policy payload file")
    parser.add_argument("--out", required=True, help="Output file for decoded 'fen turn f t p' lines")
    args = parser.parse_args()

    mod = POLICIES[args.policy]
    t0 = time.perf_counter()
    keys = load_keys(args.keys)
    with open(args.payload, "rb") as f:
        payload = f.read()
    moves, rule_hits, exc_count = mod.decode(keys, payload)
    elapsed = time.perf_counter() - t0

    with open(args.out, "w", encoding="ascii") as f:
        for (fen, turn), (fr, to, pr) in zip(keys, moves):
            f.write(f"{fen} {turn} {fr} {to} {pr}\n")

    peak_kib = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    print(
        json.dumps(
            {
                "policy": args.policy,
                "states": len(moves),
                "rule_count": len(mod.RULE_NAMES),
                "rule_hits": rule_hits,
                "exceptions": exc_count,
                "decode_seconds": round(elapsed, 4),
                "peak_rss_kib": peak_kib,
            },
            sort_keys=True,
        )
    )


if __name__ == "__main__":
    main()
