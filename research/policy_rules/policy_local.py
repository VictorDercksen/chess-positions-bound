"""Local board-feature policy (single-board features only, no key-set lookup)."""

from typing import Dict, List, Sequence, Tuple

from board5x5 import (
    CAPVAL,
    Move,
    decode_exceptions,
    encode_exceptions,
    has_any_legal_b,
    in_check_b,
    legal_moves_w_canonical,
    parse_fen,
)

CODE_FILES = ("board5x5.py", "policy_local.py")
RULE_NAMES = ("R1_stalemate", "R2_forced", "R3_terminal", "R4_local_tactical")


def predict_board(b: List[int], lms: Sequence[Move]) -> Tuple[Move, str]:
    """Predict White's defensive move from local features of board b alone."""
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

    # R3: immediate terminal move (bare enemy king or 0 Black replies) in canonical order
    best_move = lms[0]
    best_score = (-1, -1, -1, -1)
    for m in lms:
        fr, to, pr = m
        c = b[fr]
        old_t = b[to]
        if black_cnt == 2 and old_t >= 7:
            return m, "R3_terminal"
        b[fr] = 0
        b[to] = (pr + 1) if pr else c
        has_rep = has_any_legal_b(b)
        if not has_rep:
            b[fr] = c
            b[to] = old_t
            return m, "R3_terminal"
        chk = 1 if in_check_b(b) else 0
        b[fr] = c
        b[to] = old_t
        men_after = men - (1 if old_t else 0)
        score = (1 if men_after <= 5 else 0, CAPVAL[old_t], 1 if pr == 4 else 0, chk)
        if score > best_score:
            best_score = score
            best_move = m

    return best_move, "R4_local_tactical"


def encode(keys: Sequence[Tuple[str, str]], moves: Sequence[Move]) -> Tuple[bytes, Dict[str, int], int]:
    """Encode moves using local rules plus exact delta-encoded exceptions."""
    rule_hits = {name: 0 for name in RULE_NAMES}
    exc_idx: List[int] = []
    exc_ranks: List[int] = []
    for i, ((fen, turn), mv) in enumerate(zip(keys, moves)):
        if turn != "w":
            raise ValueError(f"Unsupported side to move: {turn}")
        b = parse_fen(fen)
        lms = legal_moves_w_canonical(b)
        pred, rname = predict_board(b, lms)
        if pred == mv:
            rule_hits[rname] += 1
        else:
            exc_idx.append(i)
            exc_ranks.append(lms.index(mv))
    payload = encode_exceptions(exc_idx, exc_ranks)
    return payload, rule_hits, len(exc_idx)


def decode(keys: Sequence[Tuple[str, str]], payload: bytes) -> Tuple[List[Move], Dict[str, int], int]:
    """Decode moves from keys and exceptions only (never reads reference moves)."""
    exc_map = decode_exceptions(payload)
    rule_hits = {name: 0 for name in RULE_NAMES}
    out: List[Move] = []
    for i, (fen, turn) in enumerate(keys):
        if turn != "w":
            raise ValueError(f"Unsupported side to move: {turn}")
        b = parse_fen(fen)
        lms = legal_moves_w_canonical(b)
        rank = exc_map.get(i)
        if rank is not None:
            out.append(lms[rank])
        else:
            pred, rname = predict_board(b, lms)
            rule_hits[rname] += 1
            out.append(pred)
    return out, rule_hits, len(exc_map)
