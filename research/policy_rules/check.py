"""End-to-end check for work item S12 (5x5 defensive policy rules).

Run from the repository root:
    python3 research/policy_rules/check.py
"""

import gzip
import hashlib
import json
import lzma
import os
import struct
import subprocess
import sys
import tempfile
from typing import Dict, List, Sequence, Tuple

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
REPO_ROOT = os.path.abspath(os.path.join(SCRIPT_DIR, "..", ".."))
if SCRIPT_DIR not in sys.path:
    sys.path.insert(0, SCRIPT_DIR)

import policy_baseline
import policy_closure
import policy_local
from board5x5 import has_any_legal_b, in_check_b, legal_moves_w_canonical, parse_fen
from verify import VerificationError, verify_decoded

DATA_REL = os.path.join("research", "solve", "mini", "data", "a3-Nc3.txt.gz")
EXPECTED_SHA256 = "c55aea626e14bf50a1c609ee12bb321ca8d0962f30b719fb2dc16a7d7b26d574"
EXPECTED_KEYS = 164792
EXPECTED_MOVES = 449

Key = Tuple[str, str]
Move = Tuple[int, int, int]


def sha256_file(path: str) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def load_reference(path: str) -> Tuple[List[Key], List[Move], Dict[Key, Move]]:
    rows: List[Tuple[Key, Move]] = []
    with gzip.open(path, "rt", encoding="ascii") as f:
        for line in f:
            parts = line.split()
            if not parts:
                continue
            rows.append(((parts[0], parts[1]), (int(parts[2]), int(parts[3]), int(parts[4]))))
    rows.sort(key=lambda r: r[0])
    keys = [r[0] for r in rows]
    moves = [r[1] for r in rows]
    ref_map = dict(rows)
    if len(ref_map) != len(rows):
        sys.exit(f"Input check failed: duplicate keys in {path}")
    return keys, moves, ref_map


def compress_sizes(data: bytes) -> Dict[str, int]:
    """Measure raw, gzip (level 9, mtime=0), and lzma (default preset) byte sizes."""
    gz = gzip.compress(data, compresslevel=9, mtime=0)
    xz = lzma.compress(data)
    return {"raw": len(data), "gzip9": len(gz), "lzma": len(xz)}


def bundle_bytes(parts: Sequence[Tuple[str, bytes]]) -> bytes:
    """Deterministic length-prefixed concatenation for fair compression comparison."""
    out = bytearray()
    for name, content in parts:
        nb = name.encode("utf-8")
        out.extend(struct.pack("<II", len(nb), len(content)))
        out.extend(nb)
        out.extend(content)
    return bytes(out)


def check_failed_rules(keys: Sequence[Key], moves: Sequence[Move]) -> List[dict]:
    """Evaluate two natural candidate rules that fail and retain one counterexample each."""
    results = []

    # Candidate 1: whenever a queen promotion is legal, choose a queen promotion.
    q_trig = 0
    q_hit = 0
    q_ce = None

    # Candidate 2: whenever checkmate-in-1 is legal, choose lexicographically smallest (f, t, p).
    m_trig = 0
    m_hit = 0
    m_ce = None

    for (fen, turn), mv in zip(keys, moves):
        b = parse_fen(fen)
        lms = legal_moves_w_canonical(b)
        if not lms:
            continue
        qproms = [m for m in lms if m[2] == 4]
        if qproms:
            q_trig += 1
            pred_q = min(qproms)
            if mv in qproms:
                q_hit += 1
            elif q_ce is None:
                q_ce = {"fen": fen, "turn": turn, "predicted": pred_q, "stored": mv}

        mates = []
        for m in lms:
            fr, to, pr = m
            c = b[fr]
            old_t = b[to]
            b[fr] = 0
            b[to] = (pr + 1) if pr else c
            if in_check_b(b) and not has_any_legal_b(b):
                mates.append(m)
            b[fr] = c
            b[to] = old_t
        if mates:
            m_trig += 1
            pred_m = min(mates)
            if pred_m == mv:
                m_hit += 1
            elif m_ce is None:
                m_ce = {"fen": fen, "turn": turn, "predicted": pred_m, "stored": mv}

    results.append(
        {
            "rule": "always_queen_promo",
            "triggered": q_trig,
            "matched": q_hit,
            "missed": q_trig - q_hit,
            "counterexample": q_ce,
        }
    )
    results.append(
        {
            "rule": "lex_first_mate1",
            "triggered": m_trig,
            "matched": m_hit,
            "missed": m_trig - m_hit,
            "counterexample": m_ce,
        }
    )
    for item in results:
        if item["counterexample"] is None:
            sys.exit(f"Expected counterexample for failed rule {item['rule']}")
    return results


def run_negative_controls(reference: Dict[Key, Move], valid_decoded_path: str, tmpdir: str) -> None:
    """Mutate a valid decoded file and require specific rejection for each fault."""
    with open(valid_decoded_path, "r", encoding="ascii") as f:
        lines = f.readlines()

    # 1. Changed move
    mut_changed = os.path.join(tmpdir, "neg_changed_move.txt")
    p = lines[0].split()
    bad_to = (int(p[3]) + 1) % 25
    with open(mut_changed, "w", encoding="ascii") as f:
        f.write(f"{p[0]} {p[1]} {p[2]} {bad_to} {p[4]}\n")
        f.writelines(lines[1:])
    try:
        verify_decoded(reference, mut_changed)
        sys.exit("Negative control failed: changed move was accepted")
    except VerificationError as exc:
        if exc.kind != "changed_move":
            sys.exit(f"Wrong rejection kind for changed move: {exc}")
        print(f"  [PASS] changed_move rejected -> {exc}")

    # 2. Missing key
    mut_missing = os.path.join(tmpdir, "neg_missing_key.txt")
    with open(mut_missing, "w", encoding="ascii") as f:
        f.writelines(lines[1:])
    try:
        verify_decoded(reference, mut_missing)
        sys.exit("Negative control failed: missing key was accepted")
    except VerificationError as exc:
        if exc.kind != "missing_key":
            sys.exit(f"Wrong rejection kind for missing key: {exc}")
        print(f"  [PASS] missing_key rejected -> {exc}")

    # 3. Duplicate key
    mut_dup = os.path.join(tmpdir, "neg_duplicate_key.txt")
    with open(mut_dup, "w", encoding="ascii") as f:
        f.write(lines[0])
        f.writelines(lines)
    try:
        verify_decoded(reference, mut_dup)
        sys.exit("Negative control failed: duplicate key was accepted")
    except VerificationError as exc:
        if exc.kind != "duplicate_key":
            sys.exit(f"Wrong rejection kind for duplicate key: {exc}")
        print(f"  [PASS] duplicate_key rejected -> {exc}")


def main() -> None:
    data_path = os.path.join(REPO_ROOT, DATA_REL)
    if not os.path.isfile(data_path):
        sys.exit(f"Missing input file: {data_path}")

    print("=== Milestone 1: Input Checks (not chess results) ===")
    digest = sha256_file(data_path)
    if digest != EXPECTED_SHA256:
        sys.exit(f"SHA-256 mismatch: got {digest}, expected {EXPECTED_SHA256}")
    keys, moves, ref_map = load_reference(data_path)
    n_keys = len(keys)
    n_moves = len(set(moves))
    if n_keys != EXPECTED_KEYS:
        sys.exit(f"Key count mismatch: got {n_keys}, expected {EXPECTED_KEYS}")
    if n_moves != EXPECTED_MOVES:
        sys.exit(f"Distinct move count mismatch: got {n_moves}, expected {EXPECTED_MOVES}")
    print(f"  Input file:     {DATA_REL}")
    print(f"  SHA-256:        {digest} [OK]")
    print(f"  Distinct keys:  {n_keys} [OK]")
    print(f"  Distinct moves: {n_moves} [OK]")

    policies = [
        ("baseline_dict", policy_baseline),
        ("local_rules", policy_local),
        ("closure_rules", policy_closure),
    ]

    with tempfile.TemporaryDirectory(prefix="s12_policy_rules_") as tmpdir:
        keys_path = os.path.join(tmpdir, "keys.txt")
        keys_text = "".join(f"{fen} {turn}\n" for fen, turn in keys).encode("ascii")
        with open(keys_path, "wb") as f:
            f.write(keys_text)
        key_sizes = compress_sizes(keys_text)
        print("\n=== Common Sorted Keys Cost ===")
        print(
            f"  Common keys bytes: raw={key_sizes['raw']}  "
            f"gzip9={key_sizes['gzip9']}  lzma={key_sizes['lzma']}"
        )

        print("\n=== Milestones 2 & 3: Policy Encoding, Fresh-Process Decode, and Verification ===")
        last_decoded_path = ""
        for name, mod in policies:
            payload, enc_hits, enc_exc = mod.encode(keys, moves)
            payload_path = os.path.join(tmpdir, f"{name}.bin")
            with open(payload_path, "wb") as f:
                f.write(payload)

            decoded_path = os.path.join(tmpdir, f"{name}.decoded.txt")
            decode_script = os.path.join(SCRIPT_DIR, "decode.py")
            proc = subprocess.run(
                [
                    sys.executable,
                    decode_script,
                    "--policy",
                    name,
                    "--keys",
                    keys_path,
                    "--payload",
                    payload_path,
                    "--out",
                    decoded_path,
                ],
                check=True,
                capture_output=True,
                text=True,
            )
            stats = json.loads(proc.stdout.strip())
            if stats["rule_hits"] != enc_hits or stats["exceptions"] != enc_exc:
                sys.exit(f"Encoder/decoder stat mismatch for {name}: {enc_hits} vs {stats['rule_hits']}")

            matched_total = verify_decoded(ref_map, decoded_path)
            if matched_total != EXPECTED_KEYS:
                sys.exit(f"Verified count mismatch for {name}: {matched_total}")
            last_decoded_path = decoded_path

            # Cost accounting: payload alone AND payload + all policy/engine code files
            code_parts = []
            for fname in mod.CODE_FILES:
                fpath = os.path.join(SCRIPT_DIR, fname)
                with open(fpath, "rb") as cf:
                    code_parts.append((fname, cf.read()))
            code_raw = sum(len(c) for _, c in code_parts)
            payload_sizes = compress_sizes(payload)
            total_bundle = bundle_bytes([("payload.bin", payload), *code_parts])
            total_sizes = compress_sizes(total_bundle)
            with_keys_bundle = bundle_bytes(
                [("keys.txt", keys_text), ("payload.bin", payload), *code_parts]
            )
            with_keys_sizes = compress_sizes(with_keys_bundle)

            print(f"\nPolicy: {name}")
            print(f"  Verified states:      {matched_total} / {EXPECTED_KEYS} [EXACT MATCH]")
            print(f"  Rule count:           {stats['rule_count']}")
            if stats["rule_hits"]:
                for rname, cnt in stats["rule_hits"].items():
                    pct = 100.0 * cnt / EXPECTED_KEYS
                    print(f"    {rname:<20s}: {cnt:7d} ({pct:5.2f}%)")
            print(
                f"  Exceptions:           {stats['exceptions']} "
                f"({100.0 * stats['exceptions'] / EXPECTED_KEYS:.2f}%)"
            )
            print(f"  Decode time (fresh):  {stats['decode_seconds']:.4f} s")
            print(f"  Peak RSS (fresh):     {stats['peak_rss_kib']} KiB")
            print(
                f"  Payload only bytes:   raw={payload_sizes['raw']}  "
                f"gzip9={payload_sizes['gzip9']}  lzma={payload_sizes['lzma']}"
            )
            print(f"  Policy code bytes:    raw={code_raw} ({', '.join(mod.CODE_FILES)})")
            print(
                f"  Policy total bytes:   raw={total_sizes['raw']}  "
                f"gzip9={total_sizes['gzip9']}  lzma={total_sizes['lzma']}"
            )
            print(
                f"  Keys + policy bytes:  raw={with_keys_sizes['raw']}  "
                f"gzip9={with_keys_sizes['gzip9']}  lzma={with_keys_sizes['lzma']}"
            )

        print("\n=== Negative Controls ===")
        run_negative_controls(ref_map, last_decoded_path, tmpdir)

    print("\n=== Failed Candidate Rules and Counterexamples ===")
    for item in check_failed_rules(keys, moves):
        ce = item["counterexample"]
        print(
            f"  Rule {item['rule']}: triggered={item['triggered']}, "
            f"matched={item['matched']}, missed={item['missed']}"
        )
        print(
            f"    Counterexample: {ce['fen']} {ce['turn']}  "
            f"predicted={ce['predicted']}  stored={ce['stored']}"
        )

    print("\nALL S12 CHECKS PASSED.")


if __name__ == "__main__":
    main()
