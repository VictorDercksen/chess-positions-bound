# Compressed pawn machine
`mach.txt` is read by `ChessBound/R6Gen.lean`. How it was made (paths in the programs point to /home/claude/r3/tracks):
1. `g8p.py`: constants of the present table per final pawn state (g8p.txt).
2. `kxs.cpp`: `G8=g8p.txt KAP=1 DEL=1e-5 J0=.5 ./kxs 160,170,170,150,130,70 0 3 k5.txt 2` (11 minutes): choice of the functions, 64-bit floating point.
   DEL charges large values at rare numbers of officers; without it the digits lose about 15 bits.
3. `pipe.sh k5.txt 20 20 40 b`: `gen.py` (integers, rounded up), `u8.py`, `cert6` (exact check of the certificate, repairs), `fin.py` (files 1 and 0),
   `ev6` (values of the squares, same arithmetic as the kernel; they are the numbers in the modules `R6Sq*`).
The first line of `mach.txt`: bits of the coefficients, bits of the combinations, bits of the values at the end, exponent of the comparison.
