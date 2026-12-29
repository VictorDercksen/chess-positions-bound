"""Check the twenty four-man openings with Low.play_next in a throwaway tree.

Run from the repository root. These are checks of individual games only.
They are separate from the C9 comparator.
"""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess
import tempfile


def theorem(line, index):
    c, p, w, b, n, turn, *moves = map(int, line.split())
    rook = p in (0, 7, 56, 63)
    knight = c if rook else 1 - c
    pieces = [(w, 6 + 6*c), (b, 12 - 6*c), (n, 2 + 6*knight),
              (p, (4 if rook else 1) + 6*c)]
    code = sum(piece << (4*s) for s, piece in pieces) + (turn << 256)
    if rook:
        code += 1 << (257 + (7, 0, 63, 56).index(p))
    plies = ", ".join(f"⟨{m//64},{m%64},none⟩" for m in moves)
    return f"""import ChessBound.LowGame
namespace Chess.Few
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
/-- Game {index} reaches the encoded four-man seed after {len(moves)} plies. -/
theorem opening{index} : Reachable (Low.dec {code}) :=
  Low.play_next Low.reach_initial (l := [{plies}]) (by decide +kernel)
#print axioms opening{index}
end Chess.Few
"""


def main():
    lines = Path(__file__).with_name("seeds.txt").read_text().splitlines()
    if len(lines) != 20:
        raise ValueError("Expected 20 games")
    subprocess.run(["lake", "build", "ChessBound.LowGame"], check=True)
    with tempfile.TemporaryDirectory() as tmp:
        target = Path(tmp) / "ChessBound" / "Few"
        target.mkdir(parents=True)
        paths = []
        for i, line in enumerate(lines, 1):
            path = target / f"Opening{i}.lean"
            path.write_text(theorem(line, i))
            paths.append(path)

        def check(path):
            subprocess.run(["lake", "env", "lean", str(path)], check=True)

        with ThreadPoolExecutor(max_workers=2) as pool:
            list(pool.map(check, paths))


if __name__ == "__main__":
    main()
