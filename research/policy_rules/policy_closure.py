"""Board-feature and key-set closure policy (uses only the given sorted keys)."""

from typing import Dict, List, Sequence, Tuple

from board5x5 import (
    CAPVAL,
    Move,
    black_reply_closure,
    decode_exceptions,
    encode_exceptions,
    legal_moves_w_canonical,
    mirror_key,
    parse_fen,
)

CODE_FILES = ("board5x5.py", "policy_closure.py")
RULE_NAMES = (
    "R1_stalemate",
    "R2_forced",
    "R3_terminal",
    "R4_strict_closed",
    "R5_table_closed",
    "R6_fallback",
)


def predict_board(b: List[int], lms: Sequence[Move], key_set: set) -> Tuple[Move, str]:
    """Predict White's defensive move using board features and key-set closure."""
    if not lms:
        return (-1, 0, 0), "R1_stalemate"
    if len(lms) == 1:
        return lms[0], "R2_forced"

    black_cnt = 0
    men = 0
    for x in b:
        if x:
            men += 1
            if x >= 7:
                black_cnt += 1

    strict_best: Move | None = None
    strict_score = (-1, -1)
    tb_first: Move | None = None

    for m in lms:
        fr, to, pr = m
        c = b[fr]
        old_t = b[to]
        if black_cnt == 2 and old_t >= 7:
            return m, "R3_terminal"
        men_after = men - (1 if old_t else 0)
        b[fr] = 0
        b[to] = (pr + 1) if pr else c
        has_rep, all_in, all_tb = black_reply_closure(b, key_set, men_after)
        b[fr] = c
        b[to] = old_t
        if not has_rep:
            return m, "R3_terminal"
        if men_after > 5 and all_in:
            score = (CAPVAL[old_t], 1 if pr == 4 else 0)
            if score > strict_score:
                strict_score = score
                strict_best = m
        elif (men_after <= 5 or all_tb) and tb_first is None:
            tb_first = m

    if strict_best is not None:
        return strict_best, "R4_strict_closed"
    if tb_first is not None:
        return tb_first, "R5_table_closed"
    return lms[0], "R6_fallback"


def _build_key_set(keys: Sequence[Tuple[str, str]]) -> Tuple[List[List[int]], set]:
    boards = [parse_fen(fen) for fen, _ in keys]
    key_set = {mirror_key(b) for b in boards}
    return boards, key_set


def encode(keys: Sequence[Tuple[str, str]], moves: Sequence[Move]) -> Tuple[bytes, Dict[str, int], int]:
    """Encode moves using closure rules plus exact delta-encoded exceptions."""
    boards, key_set = _build_key_set(keys)
    rule_hits = {name: 0 for name in RULE_NAMES}
    exc_idx: List[int] = []
    exc_ranks: List[int] = []
    for i, ((_, turn), b, mv) in enumerate(zip(keys, boards, moves)):
        if turn != "w":
            raise ValueError(f"Unsupported side to move: {turn}")
        lms = legal_moves_w_canonical(b)
        pred, rname = predict_board(b, lms, key_set)
        if pred == mv:
            rule_hits[rname] += 1
        else:
            exc_idx.append(i)
            exc_ranks.append(lms.index(mv))
    payload = encode_exceptions(exc_idx, exc_ranks)
    return payload, rule_hits, len(exc_idx)


def decode(keys: Sequence[Tuple[str, str]], payload: bytes) -> Tuple[List[Move], Dict[str, int], int]:
    """Decode moves from keys and exceptions only (never reads reference moves)."""
    boards, key_set = _build_key_set(keys)
    exc_map = decode_exceptions(payload)
    rule_hits = {name: 0 for name in RULE_NAMES}
    out: List[Move] = []
    for i, ((_, turn), b) in enumerate(zip(keys, boards)):
        if turn != "w":
            raise ValueError(f"Unsupported side to move: {turn}")
        lms = legal_moves_w_canonical(b)
        rank = exc_map.get(i)
        if rank is not None:
            out.append(lms[rank])
        else:
            pred, rname = predict_board(b, lms, key_set)
            rule_hits[rname] += 1
            out.append(pred)
    return out, rule_hits, len(exc_map)
