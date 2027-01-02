# C2-001: Exact counts for 15 parts of the 1.06e40 lower bound

## Summary

- **Item:** `C2-001` (`work/C2-001.md`)
- **Result:** 13 of the 15 target parts (all `a1` configurations except 19 and 37) produced exact integer counts using `research/check_v1/cnt.cpp`. Each exact count is strictly above the first program's value in `research/lower/count8_all.log` (ratios `1.094635` to `1.241380`) and within `2.07` standard deviations of the Monte Carlo sample `./mc 3000000 1` (requirement: within 3 standard deviations). Parts 19 and 37 exited immediately with `next square in C0 or in the other box: not supported` and need another program.
- **Known parts confirmed:** Parts 40, 9, and 10 reproduced the exact integers listed in `work/C2-001.md` digit-for-digit.
- **Evidence grade:** G3 (computed by the separate program `cnt.cpp` and checked against `mc.cpp` and `count8_all.log`). Two random parts were counted again on another machine (Accept criterion 3), see "Repeat by someone else".

## Environment and build

- **OS:** macOS 27.3.1 (Build 26C91), `arm64-apple-darwin27.3.0`
- **Hardware:** 12 CPU cores, 24 GiB RAM (`hw.ncpu = 12`, `hw.memsize = 25769803776`)
- **Compiler:** `Apple clang version 21.0.0 (clang-2100.5.3.3)`
- **Source changes:** None. Both `cnt.cpp` and `mc.cpp` compiled cleanly in `build/research/check_v1/` with no modifications (only one `-Wparentheses-equality` warning at `my.hpp:58`).

## Commands run

Build:
```sh
mkdir -p build/research research/check_v1/exact
cp -r research/check_v1 research/lower build/research/
cd build/research/check_v1
g++ -O2 -std=c++17 -o cnt cnt.cpp
g++ -O2 -std=c++17 -o mc mc.cpp
```

Confirmation of known parts (run via a wrapper recording `os.wait4` `ru_maxrss` and wall/user/sys times):
```sh
./cnt 40
./cnt 9
./cnt 10
```

Target 15 parts (run at most 6 at once with a 3 GiB RSS limit and a 90-minute wall-time limit per part; full stdout and stderr saved to `research/check_v1/exact/exact_N.log`):
```sh
for p in 11 14 16 17 18 19 24 25 26 28 29 30 35 37 38; do ./cnt $p; done
```

Monte Carlo sampling test (run from `build/research/check_v1`, stdout saved to `research/check_v1/exact/mc.log`):
```sh
/usr/bin/time -l ./mc 3000000 1 > ../../../research/check_v1/exact/mc.log
```
- Monte Carlo runtime: `23.54s` wall (`23.03s` user, `0.06s` sys), peak RSS `11,517,952` bytes (`11.0 MiB`).

Note on full exact integers: `cnt.cpp` uses `unsigned __int128` (`< 3.40e38`). When `2 * orbit * one_pair >= 3.3e38`, `cnt.cpp` prints `exact see product` and prints the exact `one king pair, one side to move` integer and `2*orbit(orb)` separately. The exact full products in the tables below were computed in arbitrary-precision integer arithmetic in Python (`build/verify.py`) and verified against `cnt.cpp`'s printed `exact` integer on every part where both were printed.

## Confirmation of known parts (40, 9, 10)

All three matched the exact integers in `work/C2-001.md`:

| Part | Kings | Exact (one king pair, one side to move) | Factor (`2*orbit`) | Exact full integer | First program | Ratio | MC (`3000000 1`) | z-score | Wall (s) | Peak RSS (MiB) | Match |
|---|---|---|---|---|---|---|---|---|---|---|---|
| 40 | a1h8 | `12021167348011042797944868269339885929` | 8 | `96169338784088342383558946154719087432` | `8.528874e+37` | 1.127574 | `9.6476e+37 +- 1.1e+36` | -0.28 | 29.86 | 141.2 | Yes |
| 9 | a1g1 | `14581244876257969984458849388944564111` | 32 | `466599836040255039502683180446226051552` | `4.173416e+38` | 1.118029 | `4.7492e+38 +- 5.1e+36` | -1.63 | 87.03 | 477.4 | Yes |
| 10 | a1g1 | `5375507621957917768444882801088507871` | 32 | `172016243902653368590236249634832251872` | `1.481931e+38` | 1.160757 | `1.7180e+38 +- 3.1e+36` | +0.07 | 82.48 | 364.5 | Yes |

## Exact counts for the 15 target parts

All 13 supported parts completed well within both limits (max wall time `1113.18s`, max peak RSS `690.7 MiB`). Parts 19 and 37 exited immediately with exit code 1 because `cnt.cpp` does not support a ray whose second square lies in `C0`.

### Exact integers

| Part | Kings | Status | Exact (one king pair, one side to move) | Factor (`2*orbit`) | Exact full integer | Log |
|---|---|---|---|---|---|---|
| 11 | a1g1 | OK | `3455658950401800933573302390134378626` | 32 | `110581086412857629874345676484300116032` | `exact_11.log` |
| 14 | a1h1 | OK | `12123564215486018527650352620043729785` | 16 | `193977027447776296442405641920699676560` | `exact_14.log` |
| 16 | a1h2 | OK | `53248369361657931654088865672583110937` | 32 | `1703947819573053812930843701522659549984` | `exact_16.log` |
| 17 | a1h2 | OK | `11938185312817454586709475899294532817` | 32 | `382021930010158546774703228777425050144` | `exact_17.log` |
| 18 | a1h2 | OK | `4983796667561663019086131147658187103` | 32 | `159481493361973216610756196725061987296` | `exact_18.log` |
| 19 | a1h2 | Unsupported | — (`next square in C0 or in the other box: not supported`) | — | — | `exact_19.log` |
| 24 | a1h4 | OK | `16048681734156198196371512394803321400` | 32 | `513557815492998342283888396633706284800` | `exact_24.log` |
| 25 | a1h4 | OK | `5266039101482174146433268331449376593` | 32 | `168513251247429572685864586606380050976` | `exact_25.log` |
| 26 | a1h4 | OK | `2418643614902521588256566984170517150` | 32 | `77396595676880690824210143493456548800` | `exact_26.log` |
| 28 | a1h5 | OK | `19191757874295235276657755339106927164` | 32 | `614136251977447528853048170851421669248` | `exact_28.log` |
| 29 | a1h5 | OK | `4922412023200591727382641360650986769` | 32 | `157517184742418935276244523540831576608` | `exact_29.log` |
| 30 | a1h5 | OK | `3595246542414318641495481709019478200` | 32 | `115047889357258196527855414688623302400` | `exact_30.log` |
| 35 | a1h7 | OK | `26947489310686283403207814994865032375` | 32 | `862319657941961068902650079835681036000` | `exact_35.log` |
| 37 | a1h7 | Unsupported | — (`next square in C0 or in the other box: not supported`) | — | — | `exact_37.log` |
| 38 | a1h7 | OK | `4611729639935198115927792602536088231` | 32 | `147575348477926339709689363281154823392` | `exact_38.log` |

Sum of the 13 completed exact parts: `5206073351720140177696505124361401672240` (`5.206073e+39`), compared to the first program sum `4.578870e+39` for those same 13 parts (ratio `1.136978`).

### Comparison with first program, Monte Carlo, time, and memory

| Part | Kings | Exact (`2*orbit*tot`) | First program | Exact >= First | Ratio | MC (`./mc 3000000 1`) | z-score | Within 3σ | Wall (s) | User (s) | Peak RSS (MiB) | Peak RSS (bytes) |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 11 | a1g1 | `1.105810864e+38` | `9.301810e+37` | Yes | 1.188813 | `1.1126e+38 +- 2.5e+36` | -0.27 | Yes | 183.70 | 182.14 | 413.2 | 433242112 |
| 14 | a1h1 | `1.939770274e+38` | `1.767584e+38` | Yes | 1.097413 | `1.9323e+38 +- 2.3e+36` | +0.32 | Yes | 53.15 | 52.63 | 185.3 | 194265088 |
| 16 | a1h2 | `1.703947820e+39` | `1.551169e+39` | Yes | 1.098493 | `1.7167e+39 +- 9.6e+36` | -1.33 | Yes | 408.06 | 405.06 | 556.2 | 583254016 |
| 17 | a1h2 | `3.820219300e+38` | `3.489949e+38` | Yes | 1.094635 | `3.7563e+38 +- 4.5e+36` | +1.42 | Yes | 242.83 | 241.50 | 392.0 | 411058176 |
| 18 | a1h2 | `1.594814934e+38` | `1.420587e+38` | Yes | 1.122645 | `1.5557e+38 +- 2.9e+36` | +1.35 | Yes | 250.46 | 248.62 | 326.6 | 342474752 |
| 19 | a1h2 | — (unsupported) | `9.270595e+37` | — | — | `1.4869e+38 +- 2.8e+36` | — | — | 0.51 | 0.02 | 7.4 | 7749632 |
| 24 | a1h4 | `5.135578155e+38` | `4.299724e+38` | Yes | 1.194397 | `5.2454e+38 +- 5.3e+36` | -2.07 | Yes | 845.40 | 838.33 | 656.7 | 688586752 |
| 25 | a1h4 | `1.685132512e+38` | `1.428632e+38` | Yes | 1.179543 | `1.6503e+38 +- 3.0e+36` | +1.16 | Yes | 819.50 | 813.23 | 648.5 | 680034304 |
| 26 | a1h4 | `7.739659568e+37` | `6.234722e+37` | Yes | 1.241380 | `7.6722e+37 +- 2.0e+36` | +0.34 | Yes | 831.16 | 824.57 | 690.7 | 724271104 |
| 28 | a1h5 | `6.141362520e+38` | `5.251240e+38` | Yes | 1.169507 | `6.1797e+38 +- 5.8e+36` | -0.66 | Yes | 1053.69 | 1045.16 | 679.3 | 712278016 |
| 29 | a1h5 | `1.575171847e+38` | `1.309117e+38` | Yes | 1.203232 | `1.6066e+38 +- 3.0e+36` | -1.05 | Yes | 772.29 | 766.53 | 679.0 | 711950336 |
| 30 | a1h5 | `1.150478894e+38` | `9.626153e+37` | Yes | 1.195160 | `1.1666e+38 +- 2.5e+36` | -0.64 | Yes | 1113.18 | 1104.63 | 672.6 | 705265664 |
| 35 | a1h7 | `8.623196579e+38` | `7.536273e+38` | Yes | 1.144226 | `8.7200e+38 +- 6.9e+36` | -1.40 | Yes | 465.83 | 462.04 | 630.9 | 661585920 |
| 37 | a1h7 | — (unsupported) | `1.495972e+38` | — | — | `2.3227e+38 +- 3.6e+36` | — | — | 0.51 | 0.01 | 6.0 | 6340608 |
| 38 | a1h7 | `1.475753485e+38` | `1.257636e+38` | Yes | 1.173435 | `1.4668e+38 +- 2.8e+36` | +0.32 | Yes | 203.41 | 201.98 | 471.0 | 493846528 |

*(Note: `Wall (s)` includes the 0.5s polling interval of the runner script; `User (s)` is `ru_utime` from `os.wait4` (`0.017s` for part 19, `0.014s` for part 37).)*

## Repeat by someone else

Parts 17 and 18, drawn at random, were counted again on 2 January 2027 by Claude on another machine (Linux, 4 cores), from `cnt.cpp` with SHA-256 `121aa38b19e7a20ebc5cd28c6b8618a39a7166b481c8af9fe2da82f34d41dedd`, 565 s each. Both integers are the same: `11938185312817454586709475899294532817` and `4983796667561663019086131147658187103`.

The logs of the three known parts are `exact_9.log`, `exact_10.log` and `exact_40.log`; the sampling test is `mc.log`, its time and memory `mc_time.log`.

## What was not done

- **Parts 19 and 37:** `cnt.cpp` exited with status 1 (`next square in C0 or in the other box: not supported`). As noted in `work/C2-001.md` and `research/check_v1/REPORT.md`, these configurations have a ray whose second square lies in `C0` and need a separate or extended counting program.
- **Independent rerun (Accept criterion 3):** Done for parts 17 and 18 only. The other 11 counts have not been repeated.
- **Other configurations:** Part 36 (excluded by `work/C2-001.md`, also unsupported by `cnt.cpp`) and the `b1`/`d1` configurations were not run.
- **Formal proof:** `cnt.cpp` is a C++ program (not proved in Lean).
