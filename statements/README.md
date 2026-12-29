# Theorem statements

These folders hold the reference statements for `lake comparator`. The check reads `Challenge.lean`, `comparator.json` and the trusted imports from `main`, never from the commit being judged.

| Folder | Theorem | Solution module | Statement import | Kernels |
|---|---|---|---|---|
| `reachable_inv/` | `Chess.reachable_inv` | `ChessBound.Invariant` | `ChessBound.Inv` | `--paranoid` (Lean default, Lean paranoid, `nanoda`, `lean4lean`, `con-leche`, `con-ron`) |
| `reachable_card/` | `Chess.reachable_card` | `ChessBound.Main` | `ChessBound.Rules` | Lean default and `nanoda` (from `comparator.json`) |
| `reachable_card_lower/` | `Chess.reachable_card_lower` | `ChessBound.LowMain` | `ChessBound.Rules` | Lean default and `nanoda` (from `comparator.json`) |
| `reachable_card_joint/` | `Chess.reachable_card_joint` | `ChessBound.R5Final` | `ChessBound.Rules` | Lean default (`nanoda` checks this proof in 101 parts; see `research/nanoda/`) |

Every `comparator.json` permits only `propext`, `Quot.sound` and `Classical.choice`. Each theorem proves a G1 Lean bound once accepted by the kernel (`AGENTS.md`); these files themselves are `tool` inputs to the check.

## Export and compare

Assume `base/` is a clean checkout of `main` and `head/` is the commit to judge, following `.github/workflows/check.yml` (while testing this branch before merge, copy `statements/` from `head/`). `lake comparator` requires Linux with `bubblewrap` and an empty `.lake` folder in `judge/`.

```sh
ITEM=reachable_inv   # or reachable_card, reachable_card_lower, reachable_card_joint

mkdir statement
cp -r base/ChessBound base/lakefile.toml base/lake-manifest.json base/lean-toolchain statement/
printf '\n[[lean_lib]]\nname = "Challenge"\n' >> statement/lakefile.toml
cp "base/statements/$ITEM/Challenge.lean" "base/statements/$ITEM/comparator.json" statement/
(
  cd statement
  lake build Challenge
  lake env leanexport Challenge > ../challenge.ndjson
)

mkdir judge
cp -r head/ChessBound judge/
cp statement/lakefile.toml statement/lake-manifest.json statement/lean-toolchain \
  statement/comparator.json statement/Challenge.lean judge/
```

For `reachable_inv`, run all bundled checkers:

```sh
(cd judge && lake comparator --paranoid --challenge-from-export=../challenge.ndjson)
```

For `reachable_card` and `reachable_card_lower`, omit `--paranoid` (`lean4lean` does not finish in reasonable time on the counting proofs); `comparator.json` runs `nanoda_bin` alongside Lean's kernel:

```sh
(cd judge && LEAN_NUM_THREADS=3 lake comparator --challenge-from-export=../challenge.ndjson)
```

For `reachable_card_joint`, the same command runs Lean's kernel over the full build (several hours):

```sh
(cd judge && LEAN_NUM_THREADS=3 lake comparator --challenge-from-export=../challenge.ndjson)
```

## Type check for the two large theorems

To check that `reachable_card_joint` and `reachable_card_lower` in `statements/` have the exact types stated in `ChessBound/R5Final.lean` and `ChessBound/LowMain.lean` without building the 64 square files or the `LowG*` certificates:

```sh
mkdir types
cp -r base/ChessBound base/lakefile.toml base/lake-manifest.json base/lean-toolchain types/
printf '\n[[lean_lib]]\nname = "ChallengeJoint"\n\n[[lean_lib]]\nname = "ChallengeLower"\n' >> types/lakefile.toml
cp base/statements/reachable_card_joint/Challenge.lean types/ChallengeJoint.lean
cp base/statements/reachable_card_lower/Challenge.lean types/ChallengeLower.lean

python3 - <<'PY'
from pathlib import Path

r5 = Path("head/ChessBound/R5Final.lean").read_text()
i = r5.index("namespace Chess\nopen Count")
j = r5.index(":=", i) + 2
sol_r5 = r5[i:j].replace("theorem reachable_card_joint", "theorem reachable_card_joint_sol", 1) + " sorry\nend Chess\n"

low = Path("head/ChessBound/LowMain.lean").read_text()
i2 = low.index("namespace Chess")
j2 = low.index(":=", i2) + 2
sol_low = low[i2:j2].replace("theorem reachable_card_lower", "theorem reachable_card_lower_sol", 1) + " sorry\nend Chess\n"

Path("types/CheckTypes.lean").write_text(
    "import ChallengeJoint\nimport ChallengeLower\n"
    "import ChessBound.R5Total\nimport ChessBound.LowGame\n\n"
    + sol_r5 + "\n" + sol_low + "\n"
    "def sameProp {P : Prop} (_ : P) (_ : P) : Prop := P\n"
    "set_option pp.funBinderTypes true\n"
    "#check @Chess.reachable_card_joint\n"
    "#check sameProp Chess.reachable_card_joint Chess.reachable_card_joint_sol\n"
    "#check @Chess.reachable_card_lower\n"
    "#check sameProp Chess.reachable_card_lower Chess.reachable_card_lower_sol\n"
)
PY

(
  cd types
  LEAN_NUM_THREADS=3 lake build ChallengeJoint ChallengeLower ChessBound.R5Total ChessBound.LowGame
  lake env lean CheckTypes.lean
)
```

## Controls

1. Lower one digit of the bound in `statements/reachable_card/Challenge.lean` (for example `...200724` to `...200723`), export `challenge.ndjson`, and run `lake comparator`: `compare_statements` fails and exits with code 1.
2. Export `reachable_inv` from `main`, weaken `Reachable` in `judge/ChessBound/Rules.lean` (with `judge/ChessBound/Invariant.lean` adjusted so `build_solution` succeeds), and run `lake comparator --paranoid --challenge-from-export=../challenge.ndjson`: `compare_statements` reports `Const does not match between challenge and target 'Chess.Reachable'` and exits with code 1.
